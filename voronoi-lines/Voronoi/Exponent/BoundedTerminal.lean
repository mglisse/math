import Voronoi.Exponent.OneChart

/-!
# The terminal diameter band for bounded radius to diameter ratio
-/

namespace Voronoi.Exponent

open Set Finset Local Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {s : Scale E} {C K D : ℝ} {i : Finset S.label} {q m : ℕ}

namespace Scale

noncomputable def standard (f : Frame E) : Scale E := ⟨f.N,f.normN,1,one_pos,le_rfl⟩

theorem standard_chart (f : Frame E) (X : E) : (standard f).chart X = X := by
  simp [chart,P,axis_apply,standard]

theorem standard_dual (f : Frame E) (X : E) : (standard f).dual X = X := by
  simp [dual,J,axis_apply,standard]

theorem standard_v (f : Frame E) (a : Site E) : ‖(standard f).v a‖ = 1 := by
  simp [v,J,axis_apply,standard,a.unit]

end Scale

theorem Local.far_chord (s : Scale E) (hi : i ∈ S.M) (size : 1/K ≤ S.d i/2/s.D)
    (x : S.label) : ∃ y ∈ i, 1/K ≤ ‖s.P (S.grad s i x-S.grad s i y)‖ := by
  obtain ⟨y,h,far⟩ := (S.s.mark i hi).far (S.Q i x)
  refine ⟨y,h,?_⟩
  rw [Sample.chord_size,dist_comm]
  exact size.trans (div_le_div_of_nonneg_right far s.pos.le)

theorem Nearest.LargeDiameter.standard (f : Frame E) (big : 1 ≤ C) (a : LargeDiameter C S)
    (d : ∀ i ∈ S.M, S.d i ∈ Icc (1:ℝ) 2) : OneChart (405+2*C) S := by
  refine ⟨Scale.standard f,0,?_⟩
  intro i hi
  have large : 2 ≤ 405+2*C := by linarith only [big]
  have low := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) large
  have foot (x) (hx : x ∈ i) : ‖S.Q i x‖ ≤ 402 :=
    by linarith only [a.1 _ hi _ hx,(d _ hi).2]
  have rad : S.r i ≤ 2*C := by
    linarith only [a.2 _ hi,mul_le_mul_of_nonneg_left (d _ hi).2 (zero_le_one.trans big)]
  have m := S.s.mark i hi
  refine ⟨hi,by linarith only [large],?_,?_,?_,?_,?_,.inl rfl,?_⟩
  · obtain ⟨x,hx,_⟩ := Sample.far hi
    have r : ‖S.X i-S.Q i x‖ = S.r i := m.radius _ hx
    rw [Sample.Y,Scale.standard_chart]
    linarith only [norm_sub_norm_le (S.X i) (S.Q i x),r,foot x hx,rad]
  · intro x hx
    rw [sub_zero,Sample.grad_eq,Scale.standard_dual]
    linarith only [foot x hx,big]
  · intro x hx
    rw [Sample.res_eq,Scale.standard_chart,m.radius _ hx]
    linarith only [low,m.cap,(d _ hi).1]
  · intro x hx
    rw [Sample.res_eq,Scale.standard_chart,m.radius _ hx]
    linarith only [rad]
  · intro x _
    rw [Scale.standard_v]
    linarith only [large]
  · intro x _
    apply far_chord _ hi _ x
    change 1/(405+2*C) ≤ S.d i/2/1
    rw [div_one]
    linarith only [low,(d _ hi).1]

theorem Local.AnnularCuts.bounded [ProperSpace E] (cuts : AnnularCuts E q m)
    (seed : Frame E) (big : 1 ≤ C) : Solved (BoundedBand C) q (E:=E) := by
  refine (cuts.one seed (show 1 ≤ 405+2*C by linarith only [big])).normalize ?_
  rintro S ⟨a,D,p,w⟩
  refine S.represents_inUnits 0 p (LargeDiameter.standard seed big ⟨a.1.scaled p,?_⟩
    (fun _ hi => normal_band p (w _ hi)))
  intro i hi
  rw [Sample.scaled_r,Sample.scaled_d,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (a.2 _ hi) p.le

end Voronoi.Exponent
