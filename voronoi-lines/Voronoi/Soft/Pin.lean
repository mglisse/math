import Voronoi.Soft.Radius

/-!
# The lower endpoint test with the local width of the pair
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

namespace Chord
variable (b : Chord S a K i y x)
include b

/-- At the lower end of the path, the factor may grow as the ratio
of the diameter to the chord length. This avoids square roots. -/
theorem budget (h : 1000000000000*K*ShortPairs.length S i x y ≤ S.d i) :
    ∃ E : ℝ, 1 ≤ E ∧ 1000000*E*ShortPairs.length S i x y ≤ S.d i ∧
      a i*S.d i ≤ E^2*‖side S i x y‖ := by
  have v := b.pos
  have w := b.width
  rw [length_comm] at v w
  let L := ShortPairs.length S i x y
  let E := S.d i / (1000000*L)
  have f : E*(1000000*L) = S.d i := div_mul_cancel₀ _ (mul_pos (by norm_num) v).ne'
  have g : 1000000*K ≤ E := by
    apply le_of_mul_le_mul_right _ (show 0 < 1000000*L from mul_pos (by norm_num) v)
    change 1000000000000*K*L ≤ S.d i at h
    linarith only [f,h]
  have e : 1 ≤ E := by linarith only [g,b.big]
  refine ⟨E,e,by change 1000000*E*L ≤ S.d i; linarith only [f],?_⟩
  have pe : 0 < E := zero_lt_one.trans_le e
  change a i*L ≤ K*‖side S i x y‖ at w
  rw [← f]
  linarith only [mul_le_mul_of_nonneg_left w pe.le,
    mul_le_mul_of_nonneg_right g (mul_nonneg pe.le (norm_nonneg (side S i x y)))]

theorem short_pin (h : 1000000000000*K*ShortPairs.length S i x y ≤ S.d i)
    (near : 100*‖S.Q i x-O‖ ≤ ShortPairs.length S i x y) (thin : 100*a i ≤ 1) :
    Pin S a K O i x y := by
  have v := length_pos b.hit.symm
  refine ⟨b.hit.symm,near,by linarith only [h,mul_pos b.pk v],thin,?_,b.budget h⟩
  apply le_of_mul_le_mul_left _ b.pk
  have w := b.slow
  change ‖(S.L x).u-(S.L y).u‖*S.d i ≤ K*‖side S i x y‖ at w
  linarith only [w,mul_le_mul_of_nonneg_left h (norm_nonneg ((S.L x).u-(S.L y).u)),
    mul_nonneg b.pk.le (norm_nonneg (side S i x y))]

end Chord

end
end Voronoi.Soft
