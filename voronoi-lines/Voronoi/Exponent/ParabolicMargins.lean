import Voronoi.Exponent.ParabolicBase
import Voronoi.Exponent.ShortArc

/-!
# A uniform choice of the constant in the short-arc test

The lower bounds for the common normalized height and the station
separation and the upper bound for the normalized offsets fix all
transversality margins before the arc errors are chosen.
-/

namespace Voronoi.Exponent.Mixed

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N v e a b M R : E} {G p q c K B : ℝ}

structure Margins (c K B : ℝ) : Prop where
  positive : 0 < c
  upper : 1 ≤ K
  big : 2+2*K ≤ B
  height : 1/B ≤ c
  chord : 1/B ≤ c^2
  angle : (2/B)*((2+2*K)*(2+K)) ≤ c^4/2

theorem margins_exist (pc : 0 < c) (pk : 1 ≤ K) : ∃ B, Margins c K B := by
  let L := (2+2*K)*(2+K)
  let B := max (max (2+2*K) (1/c)) (max (1/c^2) (4*L/c^4))
  have b : 2+2*K ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have pb : 0 < B := by linarith
  have h : 1/c ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have d : 1/c^2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have g : 4*L/c^4 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,pc,pk,b,?_,?_,?_⟩
  · rw [div_le_iff₀ pb,mul_comm]
    exact (div_le_iff₀ pc).mp h
  · rw [div_le_iff₀ pb,mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos pc)).mp d
  · change 2/B * L ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ pb]
    linarith only [(div_le_iff₀ (pow_pos pc 4)).mp g]

theorem Margins.two (m : Margins c K B) : 2 ≤ B := by linarith only [m.big,m.upper]

theorem Margins.norm_angle (m : Margins c K B)
    (pm : 0 < ‖M‖) (pr : 0 < ‖R‖) (bm : ‖M‖ ≤ 2+2*K) (br : ‖R‖ ≤ 2+K)
    (margin : c^4/2 ≤ |inner ℝ M R|) :
    2/B ≤ |inner ℝ (Frame.direction M) (Frame.direction R)| := by
  have pb : 0 < B := by linarith only [m.two]
  have z := (mul_le_mul_of_nonneg_left (mul_le_mul bm br pr.le (pm.le.trans bm))
    (show 0 ≤ 2/B by positivity)).trans (m.angle.trans margin)
  rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pm),abs_of_pos (inv_pos.mpr pr)]
  rw [← div_eq_inv_mul,← div_eq_inv_mul,le_div_iff₀ pm,le_div_iff₀ pr,mul_assoc]
  exact z

theorem planar_size (ue : ‖e‖ = 1) (uv : ‖v‖ = 1) : ‖planar e v‖ ≤ 1 := by
  rw [planar,norm_smul,Real.norm_eq_abs,ue,mul_one]
  exact projection ue uv

theorem gradient_size (un : ‖N‖ = 1) (ue : ‖e‖ = 1) (uv : ‖v‖ = 1) (lp : |p| ≤ K) :
    ‖gradient N v e p‖ ≤ 1+K := by
  refine (norm_add_le _ _).trans (add_le_add (planar_size ue uv) ?_)
  rwa [norm_smul,Real.norm_eq_abs,un,mul_one]

theorem residual_size (un : ‖N‖ = 1) (ue : ‖e‖ = 1) (uv : ‖v‖ = 1) (g : |G| ≤ K) :
    ‖residual N v e G‖ ≤ 2+K := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · linarith only [uv,planar_size ue uv]
  · rwa [norm_smul,Real.norm_eq_abs,un,mul_one]

theorem chord_lower (uv : ‖v‖ = 1) (fv : z N v = 0) (a b : E) (p q : ℝ) :
    (inner ℝ b v)^2-(inner ℝ a v)^2 ≤ ‖chord N v a b p q‖ := by
  have h := axis_bound uv (chord N v a b p q)
  rw [chord,gradient,gradient,inner_sub_left,inner_add_left,inner_add_left,
    station_sq,station_sq,real_inner_smul_left,real_inner_smul_left,← alt N v,
    fv,mul_zero,mul_zero,add_zero,add_zero] at h
  unfold chord gradient
  linarith only [(abs_le.mp h).1]

theorem chord_upper (un : ‖N‖ = 1) (ua : ‖a‖ = 1) (ub : ‖b‖ = 1)
    (uv : ‖v‖ = 1) (lp : |p| ≤ K) (lq : |q| ≤ K) :
    ‖chord N v a b p q‖ ≤ 2+2*K :=
  (norm_sub_le _ _).trans ((add_le_add (gradient_size un ua uv lp)
    (gradient_size un ub uv lq)).trans_eq (by ring))

theorem Margins.arc (m : Margins c K B) (un : ‖N‖ = 1) (uv : ‖v‖ = 1)
    (fv : z N v = 0) (g : |G| ≤ K) :
    1/B ≤ ‖tangent N v G‖ ∧ ‖tangent N v G‖ ≤ B ∧ ‖bend N G‖ ≤ B := by
  have pb : 0 < B := by linarith only [m.two]
  refine ⟨le_trans ?_ (speed_lower uv fv _),(norm_add_le _ _).trans ?_,?_⟩
  · rw [div_le_iff₀ pb,one_mul]
    linarith only [m.two]
  · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),un,mul_one]
    linarith only [uv,g,m.big]
  · rw [bend,norm_smul,Real.norm_eq_abs,un,mul_one]
    linarith only [g,m.big,m.upper]

end Voronoi.Exponent.Mixed
