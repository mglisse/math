import Voronoi.StationSlots.Reserve

/-!
# Paying for a window without a long chord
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

theorem fixed {w : Fin m → (Fin (slots b+1) ↪o Fin n)} (cfg : Setup d b J H G δ)
    (pc : c ≤ δ) (q₀ : Window T V E L P₀ Y c ε η R H τ) (p : Jumps T V E P₀)
    (sub : F ⊆ E) (i : Fin m) (q : ∀ e ∈ F, within T P₀ w e i) :
    ThinAt V F (localCost b J L) :=
  both cfg pc (q₀.sub sub (after w i)) (low p sub i q)

def Beyond (T : Table S Z n) (P₀ : Stations.Data S.label)
    (s : Fin m → (Fin (k+1) ↪o Fin n)) (F : Finset Z) (s₀ : Fin m → Z → Fin k) :=
  ∀ i, ∀ e ∈ F, P₀.time (T.X (s i 0) e) < len T (after s i (s₀ i e)) e

theorem beyond (b : 0 < k) (p : ∀ i, ∀ e ∈ F, ¬within T P₀ s e i) :
    ∃ s₀, Beyond T P₀ s F s₀ := by
  have pick (i : Fin m) (e : Z) : ∃ t : Fin k, e ∈ F →
      P₀.time (T.X (s i 0) e) < len T (after s i t) e := by
    by_cases h : e ∈ F
    · obtain ⟨j,r⟩ := not_forall.mp (p i e h)
      exact ⟨j,fun _ => lt_of_not_ge r⟩
    exact ⟨⟨0,b⟩,fun l => (h l).elim⟩
  choose f h using pick
  exact ⟨f,h⟩

end
end Voronoi.StationSlots
