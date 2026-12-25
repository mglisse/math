import Voronoi.StationSlots.Small

/-!
# Using a spare pressure in each window
-/

namespace Voronoi.StationSlots

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows StationBands
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {s : Fin m → (Fin (k+1) ↪o Fin n)} {s₀ : Fin m → Z → Fin k}
variable {i' j' : Fin m} {q₁ q₂ : Fin k}

/-- The gap to the diameters at later roots suffices. -/
def Jumps (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (P₀ : Stations.Data S.label) :=
  ∀ ⦃e z⦄, Walk V E e 4 z → ∀ i j, i < j →
    100000*P₀.time (T.X i e) ≤ P₀.diam (T.X j z)

def after (s : Fin m → (Fin (k+1) ↪o Fin n)) (i : Fin m) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun u : Fin k => s i u.succ)
    (fun _ _ l => (s i).strictMono (Fin.succ_lt_succ_iff.mpr l))

theorem reserve (s : Fin m → (Fin (k+1) ↪o Fin n)) (i : Fin m) (j : Fin k) :
    s i 0 < after s i j :=
  (s i).strictMono (Fin.succ_pos j)

def within (T : Table S Z n) (P₀ : Stations.Data S.label)
    (s : Fin m → (Fin (k+1) ↪o Fin n)) (e : Z) (i : Fin m) :=
  ∀ j, len T (after s i j) e ≤ P₀.time (T.X (s i 0) e)

theorem low (p : Jumps T V E P₀) (sub : F ⊆ E) (i : Fin m)
    (q : ∀ e ∈ F, within T P₀ s e i) :
    Short (T.pick (after s i)) V F P₀ := by
  intro e m z u h j l
  exact (mul_le_mul_of_nonneg_left (q _ m j) (by norm_num : (0:ℝ) ≤ 100000)).trans
    (p (one (sub m) (sub u) h) _ _ (reserve s i l))

end
end Voronoi.StationSlots
