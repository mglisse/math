import Voronoi.PathMoves.Ordered

/-!
# One observation of escape from each window
-/

namespace Voronoi.PathMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

def Free (T : Table S Z n) (r : Fin n → Z → ℝ) (Y : Z → R3) (G : ℝ)
    (s : Fin m → (Fin b ↪o Fin n)) (E : Finset Z) (s₀ : Fin m → Z → Fin b) :=
  ∀ i, ∀ e ∈ E, ∀ a, ∃ j, r (s i j) e < 4*G*RadialMoves.step T Y (s i (s₀ i e)) e a

theorem free (pb : 0 < b) (p : ∀ i, ∀ e ∈ E, ¬Fixed (T.pick (s i)) Y (r ∘ s i) G e) :
    ∃ s₀, Free T r Y G s E s₀ := by
  have pick (i : Fin m) (e : Z) : ∃ t : Fin b, e ∈ E →
      ∀ a, ∃ j, r (s i j) e < 4*G*RadialMoves.step T Y (s i t) e a := by
    by_cases h : e ∈ E
    · have t := p i e h
      unfold Fixed at t
      push Not at t
      obtain ⟨j,u⟩ := t
      exact ⟨j,fun _ => u⟩
    exact ⟨⟨0,pb⟩,fun l => (h l).elim⟩
  choose f h using pick
  exact ⟨f,h⟩

end
end Voronoi.PathMoves
