import Voronoi.ThinCodes.Growth

/-!
# Reducing arbitrary lengths to comparable ones
-/

namespace Voronoi.ThinCodes

open Finset Exponent Exponent.Count Compression SmallStars
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}
variable {X γ : Type} {K η R₀ δ θ : ℝ} {D : Z → ℝ} {k : ℕ}

theorem capped {M : ℝ} (p : One V E (Large D M))
    (q : ∀ a, Few V E a (Close D θ) (Large D M))
    (u : ∀ e ∈ E, 0 < D e) (big : 0 < M) (small : 0 < θ) {c : ℝ → Fin n}
    (code : ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → c x = c y → ‖x-y‖ < θ/M)
    (test : ∀ F ⊆ E, ratio V F D M → ThinAt V F J) :
    ThinAt V E (n*2+(n*2+J)) := by
  refine trim p (fun a _ => degree (q a) u big small code) ?_
  intro F s h
  exact test F s fun a _ m _ l v => limited (h a _ l) (s m) v.symm

end
end Voronoi.ThinCodes
