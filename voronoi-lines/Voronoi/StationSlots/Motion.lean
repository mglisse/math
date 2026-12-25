import Voronoi.StationSlots.Choices

/-!
# Long chords selected independently still have gaps across four edges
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

variable (q₀ : Window T V E L P₀ Y c ε η R H τ)

include q₀

theorem long (p : Jumps T V E P₀) (sub : F ⊆ E) (h : EscapeRows.Windows s)
    (u : Beyond T P₀ s F s₀) :
    Long (selected T s s₀) V F Y := by
  have high (i) (z) (l : z ∈ F) : P₀.diam (T.X (s i 0) z) < len (selected T s s₀) i z :=
    (time q₀ (sub l) _).trans_lt (u i _ l)
  have g : 1000 ≤ H := by linarith only [q₀.size]
  constructor
  · intro e z r i j
    apply lt_of_le_of_lt _ (high j z r.last)
    exact (mul_le_mul_of_nonneg_right g dist_nonneg).trans
      (q₀.pin (r.sub sub) (after s i (s₀ i e)) (s j 0))
  · intro e z r j
    apply lt_of_le_of_lt _ (high j z r.last)
    exact (mul_le_mul_of_nonneg_right g dist_nonneg).trans
      (q₀.base (r.sub sub) (s j 0) true)
  intro e z r i j lt
  have m := sub r.root
  let l := s i (s₀ i e).succ
  have d : len T l e ≤ P₀.time (T.X l e) := (reaching q₀ m _).trans (time q₀ m _)
  apply lt_of_le_of_lt _ (high j z r.last)
  change 100*len T l e ≤ _
  have g₁ := p (r.sub sub) l _ (h lt (s₀ i e).succ 0)
  linarith only [g₁,d,show 0 ≤ len T l e from dist_nonneg]

end
end Voronoi.StationSlots
