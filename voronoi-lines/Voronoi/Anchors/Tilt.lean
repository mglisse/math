import Voronoi.Anchors.Change

/-!
# Moving the horizontal plane by the permitted tilt
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B α θ κ : ℝ} {M' O : R3} {a : Finset S.label → ℝ}

open Height

theorem h_shift (unit : ‖M'‖ = 1) {X : R3} (perp : z N X = 0) :
    ‖h M' X-X‖ ≤ ‖M'-N‖*‖X‖ := by
  have v := abs_real_inner_le_norm (M'-N) X
  rw [inner_sub_left,← alt,← alt,perp,sub_zero] at v
  rwa [Height.horizontal,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,unit,mul_one]

theorem h_error (un : ‖N‖ = 1) (um : ‖M'‖ = 1) :
    ‖h M' (S.X i-S.X j)-S.W N i‖ ≤ ‖M'-N‖*‖S.W N i‖+‖S.W N j‖+
      |S.Z N i-S.Z N j| * ‖M'-N‖ := by
  have e : S.X i-S.X j = S.W N i-S.W N j + (S.Z N i-S.Z N j) • N := by
    unfold Sample.Z Sample.W
    rw [sub_smul,sub_add_sub_comm,Height.split,Height.split]
  have z : ‖h M' N‖ ≤ ‖M'-N‖ := by
    simpa only [one_smul,norm_sub_rev N M'] using (Grouping.offset_horizontal um N 1)
  rw [e,map_add,map_sub,map_smul,add_sub_right_comm,sub_right_comm (h M' (S.W N i))]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h_shift um (right un _)) (h_bound um _))) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left z (abs_nonneg _)

structure Turn (N M' : R3) (S : Sample R3 χ) : Prop where
  un : ‖N‖ = 1
  um : ‖M'‖ = 1
  close : ‖M'-N‖ ≤ 1/100
  tilt : ∀ i ∈ S.M, ‖M'-N‖ ≤ S.d i/1000
  height : ∀ i ∈ S.M, S.Z N i ∈ Set.Icc (1:ℝ) 2
  foot : Tiny (1/100) S

namespace Turn

variable (v : Turn N M' S)
include v

theorem band (hi : i ∈ S.M) : β S N i ≤ ‖S.W N i‖ ∧ ‖S.W N i‖ ≤ 2*β S N i := by
  have p := v.height _ hi
  have z := wsize (zero_lt_one.trans_le p.1)
  have f : 0 ≤ β S N i := div_nonneg (norm_nonneg _) (zero_le_one.trans p.1)
  constructor <;> linarith only [z,mul_le_mul_of_nonneg_right p.1 f,mul_le_mul_of_nonneg_right p.2 f]

theorem price (hi : i ∈ S.M) (hj : j ∈ S.M) (le : S.Z N i ≤ S.Z N j) :
    (S.Z N j-S.Z N i)*‖M'-N‖ ≤ (β S N i+β S N j)/50 := by
  have b := change_height v.foot le_rfl hi hj (v.height _ hi) (v.height _ hj) le
  linarith only [b,mul_le_mul_of_nonneg_left (v.tilt _ hi) (sub_nonneg.mpr le)]

theorem estimate (hi : i ∈ S.M) (hj : j ∈ S.M) (gap : 16*β S N j ≤ β S N i) :
    ‖h M' (S.X i-S.X j)‖ ∈ Set.Icc (β S N i/2) (3*β S N i) := by
  have h : |S.Z N i-S.Z N j| * ‖M'-N‖ ≤ (β S N i+β S N j)/50 := by
    rcases le_total (S.Z N i) (S.Z N j) with l|l
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
      exact v.price hi hj l
    · rw [abs_of_nonneg (sub_nonneg.mpr l),add_comm (β S N i)]
      exact v.price hj hi l
  have a : |‖Height.h M' (S.X i-S.X j)‖ - ‖S.W N i‖| ≤
      ‖S.W N i‖/100 + ‖S.W N j‖ + (β S N i+β S N j)/50 := by
    refine (abs_norm_sub_norm_le _ _).trans ((h_error v.un v.um).trans ?_)
    linarith only [h,mul_le_mul_of_nonneg_right v.close (norm_nonneg (S.W N i))]
  obtain ⟨l,u⟩ := abs_le.mp a
  obtain ⟨e,f⟩ := v.band hi
  constructor <;> linarith only [l,u,e,f,gap,(v.band hj).2,norm_nonneg (S.W N i)]

end Turn

end
end Voronoi.Anchors
