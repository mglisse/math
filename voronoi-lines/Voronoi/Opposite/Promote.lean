import Voronoi.Opposite.Light
import Voronoi.ShortPairs.Four

/-!
# Any further return forces the stronger width hypotheses
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

theorem Visit.promote (f : Visit S a K O i x y) (p : Setup S a t K)
    (g : Visit S a K O j x y) (step : 1000000000000*length S i x y ≤ length S j x y) :
    Pin S a K O i x y := by
  apply f.heavy p
  by_contra! h
  have v := length_pos f.hit
  have w := length_pos g.hit
  have u := Chords.slope_nonneg S x y
  have b : Jump S i j x y := by
    refine ⟨f.hit,g.hit,by linarith only [v,step],?_,?_,
      p.normals _ f.hit.mem _ f.hit.left _ g.hit.mem _ g.hit.left,?_⟩
    · linarith only [f.near,g.near,step,v,norm_sub_le_norm_sub_add_norm_sub (S.Q i x) O (S.Q j x),
        norm_sub_rev O (S.Q j x)]
    · exact (p.tilt _ f.hit.mem y f.hit.right x f.hit.left).trans (by linarith only [f.thin])
    linarith only [h,mul_le_mul_of_nonneg_left step u]
  have z : max ‖side S i x y‖ (Chords.slope S x y*length S i x y) ≤
      100000000*Chords.slope S x y*length S i x y := by
    exact max_le h.le (by linarith only [mul_nonneg u v.le])
  apply b.impossible p.toMeasurements
  apply le_of_mul_le_mul_right _ v
  have t := f.covered
  unfold Covered at t
  linarith only [t,mul_le_mul_of_nonneg_left z (S.positive_d _ f.hit.mem).le]

end
end Voronoi.Opposite
