import Voronoi.Exponent.Height

/-!
# Foot errors for the direct height bound

The horizontal shift of a foot is controlled by its station change.
The vertical shift gains another factor of the tilt. The estimates
give a concrete tolerance for (37) of EXPONENT.md.
-/

namespace Voronoi.Exponent.Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X Y O D L Q R U : E} {i j : Site E} {b c δ M : ℝ}

theorem h_bound (unit : ‖N‖ = 1) (X : E) : ‖h N X‖ ≤ ‖X‖ := by
  nlinarith only [normSq unit X,norm_nonneg X,sq_nonneg (z N X)]

theorem z_bound (unit : ‖N‖ = 1) (X : E) : |z N X| ≤ ‖X‖ := by
  simpa only [alt,unit,one_mul] using abs_real_inner_le_norm N X

theorem station_change (unit : ‖N‖ = 1) (j : Site E) (X O : E) :
    |j.station X-j.station O| ≤ ‖h N (X-O)‖+|z N j.u| * |z N (X-O)| := by
  rw [Site.station,Site.station,← inner_sub_right,dot unit,← abs_mul]
  have e := abs_real_inner_le_norm (h N j.u) (h N (X-O))
  exact (abs_add_le _ _).trans (add_le_add (e.trans
    ((mul_le_mul_of_nonneg_right ((h_bound unit _).trans_eq j.unit) (norm_nonneg _)).trans_eq
      (one_mul _))) le_rfl)

theorem shift (unit : ‖N‖ = 1) (tilt : |z N j.u| ≤ b)
    (dx : ‖h N (X-O)‖ ≤ δ*b) (dz : |z N (X-O)| ≤ δ) :
    ‖h N (j.foot X)-h N (j.foot O)‖ ≤ 2*δ*b ∧
    |z N (j.foot X)-z N (j.foot O)| ≤ 2*δ*b^2 := by
  have pb := (abs_nonneg _).trans tilt
  have p := (abs_nonneg _).trans dz
  have station : |j.station X-j.station O| ≤ 2*δ*b :=
    (station_change unit j X O).trans (by
      linarith only [dx,mul_le_mul tilt dz (abs_nonneg _) pb])
  have eq : j.foot X-j.foot O = (j.station X-j.station O) • j.u := by
    rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,sub_smul]
  rw [← map_sub,← map_sub,eq,map_smul,map_smul,norm_smul,Real.norm_eq_abs,
    smul_eq_mul,abs_mul]
  exact ⟨(mul_le_mul station ((h_bound unit _).trans_eq j.unit)
    (norm_nonneg _) (by positivity)).trans_eq (mul_one _),
    (mul_le_mul station tilt (abs_nonneg _) (by positivity)).trans_eq (by ring)⟩

noncomputable def slope (N Q : E) : E := -(z N Q)⁻¹ • h N Q

theorem slope_id (hz : 0 < z N Q) : h N Q + z N Q • slope N Q = 0 := by
  rw [slope,neg_smul,smul_neg,smul_smul,mul_inv_cancel₀ hz.ne',one_smul,add_neg_cancel]

theorem slope_size (pb : 0 < b) (pc : 0 < c) (low : c*b^2 ≤ z N Q)
    (bound : ‖h N Q‖ ≤ M*b) : b*‖slope N Q‖ ≤ M/c := by
  have p := (show 0 < c*b^2 by positivity).trans_le low
  have pm : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans bound) pb
  rw [slope,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr p)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left low pm,
    mul_le_mul_of_nonneg_left bound (show 0 ≤ b*c by positivity)]

/-- Large reference foot Q, large winning foot D and small winning
foot R at a different center. All tolerances use the same b. -/
theorem approximate_chord (pb : 0 < b) (pc : 0 < c) (err : 0 ≤ δ)
    (small : 3*δ ≤ c) (low : 2*c*b^2 ≤ z N Q) (bound : ‖h N Q‖ ≤ M*b)
    (dh : ‖h N D-h N Q‖ ≤ 2*δ*b) (dz : |z N D-z N Q| ≤ 2*δ*b^2)
    (rh : ‖h N R‖ ≤ δ*b) (rz : |z N R| ≤ δ*b^2) :
    Approx N (D-R) (slope N Q) (3*δ*(1+M/c)/(c*b)) := by
  have l : c*b^2 ≤ z N Q := by linarith only [low,mul_pos pc (sq_pos_of_pos pb)]
  refine approximate pb pc (by positivity) ?_ (slope_size pb pc l bound)
    (slope_id ((show 0 < c*b^2 by positivity).trans_le l)) ?_ ?_
  · rw [map_sub]
    linarith only [low,(abs_le.mp dz).1,(abs_le.mp rz).2,
      mul_le_mul_of_nonneg_right small (sq_nonneg b)]
  · rw [map_sub,sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith only [dh,rh])
  · rw [map_sub,sub_right_comm]
    exact (abs_sub _ _).trans (by linarith only [dz,rz])

theorem approximate_sites (unit : ‖N‖ = 1) (pb : 0 < b) (pc : 0 < c)
    (small : 3*δ ≤ c) (tilt : |z N j.u| ≤ b)
    (low : 2*c*b^2 ≤ z N (j.foot O)) (bound : ‖h N (j.foot O)‖ ≤ M*b)
    (dx : ‖h N (X-O)‖ ≤ δ*b) (dz : |z N (X-O)| ≤ δ)
    (rh : ‖h N (i.foot Y)‖ ≤ δ*b) (rz : |z N (i.foot Y)| ≤ δ*b^2) :
    Approx N (j.foot X-i.foot Y) (slope N (j.foot O)) (3*δ*(1+M/c)/(c*b)) :=
  approximate_chord pb pc ((abs_nonneg _).trans dz) small low bound
    (shift unit tilt dx dz).1 (shift unit tilt dx dz).2 rh rz

end Voronoi.Exponent.Height
