import Voronoi.Anchors.Views

/-!
# Localization relative to an actual viewing direction
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

open Height

namespace Scene

variable (d : Scene δ ε H N S)
include d

theorem error (hi : i ∈ S.M) : |S.Z N i-S.r i| ≤ 2*‖S.W N i‖+2*S.d i := by
  calc
    _ ≤ |S.Z N i-‖S.X i‖| + |‖S.X i‖-S.r i| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (((Grouping.offset_height d.vertical _ _).trans_eq
      (d.toBase.chord hi N)).trans (d.lower hi)) (d.toBase.length hi)

theorem axis (p : 0 ≤ M) (cost : 2*M+2 ≤ C) (bound : CloseAxis S N M) :
    Axis S N C := by
  refine ⟨d.vertical,?_⟩
  intro i hi x hx
  have r := S.positive_r i hi
  have pd := (S.positive_d i hi).le
  have a := mul_le_mul_of_nonneg_right cost pd
  have b := mul_nonneg p pd
  have h := bound i hi
  have y := d.mark.bound d.small hi hx
  have q : ‖(S.L x).foot (S.X i)‖ ≤ C*S.d i := by
    change ‖S.Q i x‖ ≤ _
    linarith only [a,b,y]
  have z := d.alt hi
  refine ⟨z,?_,?_,q,((S.L x).sizes _).1.trans q,((S.L x).sizes _).2.trans q,
    ((S.L x).tilt d.vertical z).trans ?_⟩
  · rw [← div_self r.ne',← sub_div,abs_div,abs_of_pos r]
    apply div_le_div_of_nonneg_right _ r.le
    change |S.Z N i-S.r i| ≤ _
    linarith only [d.error hi,h,a]
  · change ‖S.W N i‖ ≤ _
    linarith only [a,b,pd,h]
  · apply div_le_div_of_nonneg_right _ z.le
    change ‖S.Q i x‖ + ‖S.W N i‖ ≤ _
    linarith only [a,b,y,h]

theorem same (e : ∀ i ∈ S.M, view S i = N) : Along 201 H S := by
  refine ⟨d.diam,N,d.axis (M:=0) le_rfl (by norm_num) ?_⟩
  intro i hi
  simpa only [e i hi,dist_self,mul_zero,zero_mul] using d.upper hi

end Scene

end
end Voronoi.Anchors
