import Voronoi.ThinCodes.Ratios

/-!
# Grouping chords of comparable lengths at each vertex
-/

namespace Voronoi.ThinCodes

open Exponent.Nearest
open Finset Exponent Exponent.Count Compression SmallStars
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}
variable {X γ : Type} {K η R₀ δ θ : ℝ} {D : Z → ℝ} {k : ℕ}

theorem bands (p : ratio V E D R₀) (u : ∀ e ∈ E, 0 < D e) (big : R₀ ≤ 2^k)
    (test : ∀ F ⊆ E, F.Nonempty → ∀ t, 0 < t → band F D t → ThinAt V F J) :
    ThinAt V E (J*(k+1)) := by
  refine by_code (Dyadic.idx ∘ D) (p.size u big) ?_
  rintro F s ⟨e,m⟩ h
  let d := (2:ℝ)^Dyadic.idx (D e)
  refine test F s ⟨_,m⟩ (d/4) (by unfold d; positivity) ?_
  intro w g
  have v : D w ∈ Set.Icc d (2*d) := Dyadic.band (u _ (s g)) (h w g e m)
  constructor <;> linarith only [v.1,v.2]

end
end Voronoi.ThinCodes
