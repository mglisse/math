import Voronoi.Exponent.Tube

/-!
# From opposite signs to a fixed direction and a small value

This is the estimate (21) in units of the transverse component. It
works on an arbitrary set of positive radii I in one comparison
regime. The two signs can be at very different radii.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Quad E} {N T L Z U : E} {K ξ t c η u d : ℝ} {I : Set ℝ}
variable {f : Frame E} {a b : ℝ}

theorem val_nonneg (big : 1 ≤ K) (small : 0 ≤ ξ) (ne : 0 ≤ η) : 0 ≤ valErr K ξ η := by
  have p := zero_lt_one.trans_le big
  have cp := zero_lt_one.trans_le (cost_bounds big).1
  unfold valErr gradErr dotErr
  positivity

theorem Leading.low (h : Leading G N T K ξ t L c) (tube : Tube N T K ξ Z)
    (tiny : ξ ≤ 1) (pos : 0 ≤ G.value (t • Z)) :
    -(valErr K ξ ξ * ‖L‖) ≤ inner ℝ L T := by
  have r := (abs_le.mp (h.value tube tiny)).2
  by_contra! contra
  have a := mul_nonneg (val_nonneg h.pk h.small h.small) (norm_nonneg L)
  have s := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.cn h.pt.le)
    (contra.le.trans (neg_nonpos.mpr a))
  linarith only [s,pos,r,mul_lt_mul_of_pos_left contra h.pt]

theorem Leading.high (h : Leading G N T K ξ t L c) (tube : Tube N T K ξ Z)
    (tiny : ξ ≤ 1) (neg : G.value (t • Z) ≤ 0) :
    inner ℝ L T ≤ valErr K ξ ξ * ‖L‖ := by
  have r := (abs_le.mp (h.value tube tiny)).1
  by_contra! contra
  have a := mul_nonneg (val_nonneg h.pk h.small h.small) (norm_nonneg L)
  have s := mul_nonneg (mul_nonneg h.cn h.pt.le) (a.trans contra.le)
  linarith only [s,neg,r,mul_lt_mul_of_pos_left contra h.pt]

/-- Leading vectors at all scales are positive multiples of U. -/
def Run (G : Quad E) (N T : E) (K ξ : ℝ) (I : Set ℝ) (U : E) : Prop :=
  ∀ t ∈ I, ∃ l : ℝ, 0 < l ∧ ∃ c, Leading G N T K ξ t (l • U) c

structure Signs (G : Quad E) (N T : E) (K ξ : ℝ) (I : Set ℝ) : Prop where
  plus : ∃ t ∈ I, ∃ Z, Tube N T K ξ Z ∧ 0 ≤ G.value (t • Z)
  minus : ∃ t ∈ I, ∃ Z, Tube N T K ξ Z ∧ G.value (t • Z) ≤ 0

theorem Run.along (run : Run G N T K ξ I U) (signs : Signs G N T K ξ I)
    (tiny : ξ ≤ 1) : |inner ℝ U T| ≤ valErr K ξ ξ * ‖U‖ := by
  rw [abs_le]
  constructor
  · obtain ⟨t,ht,Z,tube,good⟩ := signs.plus
    obtain ⟨l,pl,c,h⟩ := run _ ht
    have low := h.low tube tiny good
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos pl] at low
    apply le_of_mul_le_mul_left _ pl
    linarith only [low]
  · obtain ⟨t,ht,Z,tube,good⟩ := signs.minus
    obtain ⟨l,pl,c,h⟩ := run _ ht
    have high := h.high tube tiny good
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos pl] at high
    apply le_of_mul_le_mul_left _ pl
    linarith only [high]

noncomputable def axisErr (K ξ : ℝ) := cost K*ξ + K*(valErr K ξ ξ + cost K*ξ)

theorem Leading.off_axis (h : Leading G f.N T K ξ t L c)
    (direction : Transverse f T a b) (margin : 1 ≤ K*a)
    (along : |inner ℝ L T| ≤ valErr K ξ ξ * ‖L‖) :
    ‖L - inner ℝ L f.e • f.e‖ ≤ axisErr K ξ * ‖L‖ := by
  have eq : L - inner ℝ L f.e • f.e = inner ℝ L f.N • f.N + inner ℝ L f.T • f.T := by
    exact sub_eq_of_eq_add (f.split L)
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,f.normN,f.normT,mul_one,mul_one]
  have k := zero_le_one.trans h.pk
  unfold axisErr
  linarith only [h.normal,mul_le_mul_of_nonneg_left (direction.coord L) k,
    mul_le_mul_of_nonneg_right margin (abs_nonneg (inner ℝ L f.T)),
    mul_le_mul_of_nonneg_left along k,mul_le_mul_of_nonneg_left h.normal k]

theorem Leading.center_value (h : Leading G N T K ξ t L c) (tiny : ξ ≤ 1)
    (along : |inner ℝ L T| ≤ valErr K ξ ξ * ‖L‖) :
    |G.value (t • T)| ≤ 3/2 * valErr K ξ ξ * t * ‖L‖ := by
  have htube : Tube N T K ξ T :=
    ⟨0,0,by rw [abs_zero]; exact zero_le_one.trans h.pk,
      by rw [norm_zero]; exact h.small,by simp⟩
  have h₀ := h.value htube tiny
  have scaled := mul_le_mul_of_nonneg_left along (mul_pos
    (add_pos_of_pos_of_nonneg zero_lt_one h.cn) h.pt).le
  have ub := mul_le_mul_of_nonneg_right h.ct (mul_nonneg
    (mul_nonneg (val_nonneg h.pk h.small h.small) h.pt.le) h.pos.le)
  have r := abs_sub (2*G.value (t • T)-(1+c)*t*inner ℝ L T) (-((1+c)*t*inner ℝ L T))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_mul ((1+c)*t),abs_of_pos (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one h.cn) h.pt)] at r
  linarith only [r,scaled,ub,h₀]

/-- In the tube, the gradient is close to the same signed e-axis all
along the run. The line value uses the smaller witness tolerance ξ. -/
def Controlled (G : Quad E) (f : Frame E) (T : E) (K η ε ε₁ : ℝ) (I : Set ℝ) : Prop :=
  ∃ u : ℝ, ∀ t ∈ I, ∃ l : ℝ, 0 < l*u ∧
    |G.value (t • T)| ≤ ε₁ * t * |l| ∧
    ∀ Z, Tube f.N T K η Z → ‖G.grad (t • Z) - l • f.e‖ ≤ ε * |l|

theorem Run.control (run : Run G f.N T K ξ I U) (sg : Signs G f.N T K ξ I)
    (tiny : ξ ≤ 1) (direction : Transverse f T a b) (margin : 1 ≤ K*a)
    (small : axisErr K ξ ≤ 1/2) (ne : 0 ≤ η) :
    Controlled G f T K η (2*(gradErr K ξ η + axisErr K ξ)) (3*valErr K ξ ξ) I := by
  refine ⟨inner ℝ U f.e,?_⟩
  intro t ht
  obtain ⟨l,pl,c,h⟩ := run _ ht
  have tr : |inner ℝ (l • U) T| ≤ valErr K ξ ξ * ‖l • U‖ := by
    rw [real_inner_smul_left,abs_mul,norm_smul,Real.norm_eq_abs,abs_of_pos pl]
    linarith only [mul_le_mul_of_nonneg_left (run.along sg tiny) pl.le]
  have axis := h.off_axis direction margin tr
  let r := inner ℝ (l • U) f.e
  have mag : ‖l • U‖ ≤ 2*|r| := by
    have d := norm_le_norm_sub_add (l • U) (r • f.e)
    rw [norm_smul r,Real.norm_eq_abs,f.norme,mul_one] at d
    unfold r at *
    linarith only [d,axis,mul_le_mul_of_nonneg_right small h.pos.le]
  have one := zero_lt_one.trans_le h.pk
  have pe := val_nonneg h.pk h.small h.small
  have pc := h.cost_pos
  refine ⟨r,?_,?_,?_⟩
  · have nz : r ≠ 0 := by
      intro z
      rw [z,abs_zero,mul_zero] at mag
      exact h.pos.not_ge mag
    have rn : inner ℝ U f.e ≠ 0 := fun e => nz (by unfold r; rw [real_inner_smul_left,e,mul_zero])
    unfold r
    rw [real_inner_smul_left,mul_assoc,← sq]
    exact mul_pos pl (sq_pos_of_ne_zero rn)
  · linarith only [h.center_value tiny tr,
      mul_le_mul_of_nonneg_left mag (mul_nonneg pe h.pt.le)]
  · intro Z tube
    have bound := norm_sub_le (G.grad (t • Z) - l • U) (r • f.e - l • U)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (r • f.e)] at bound
    have a₀ : 0 ≤ gradErr K ξ η + axisErr K ξ := by
      have p := h.small
      unfold gradErr axisErr
      positivity
    have coef := mul_le_mul_of_nonneg_left mag a₀
    change ‖l • U - r • f.e‖ ≤ _ at axis
    linarith only [bound,h.estimate tube,axis,coef]

/-- Comparison (21) in both regimes and with arbitrary bounded normal
motion. The only sign information consists of two inner witnesses and
the two selected outer witnesses. -/
theorem control (h : Geometry G f.N K ξ)
    (direction : Transverse f T a b) (unit : ‖T‖ = 1) (margin : 1 ≤ K*a)
    (bound : 48*K^3*ξ ≤ 1) (tiny : ξ ≤ 1) (small : axisErr K ξ ≤ 1/2)
    (ne : 0 ≤ η)
    (scales : ∀ t ∈ I, Radial G K ξ d t)
    (cut : (∀ t ∈ I, G.s*t ≤ ξ*G.p) ∨ (∀ t ∈ I, G.p ≤ ξ*G.s*t))
    (outer : Signs G f.N T K ξ I) :
    Controlled G f T K η (2*(gradErr K ξ η + axisErr K ξ)) (3*valErr K ξ ξ) I := by
  rcases cut with first|second
  · have run : Run G f.N T K ξ I G.g := by
      intro t ht
      refine ⟨1,zero_lt_one,1,?_⟩
      rw [one_smul]
      exact leading_first h (scales _ ht) (first _ ht) f.normN unit
    exact run.control outer tiny direction margin small ne
  · have run : Run G f.N T K ξ I (G.H T) := fun t ht =>
      ⟨t,(scales _ ht).pt,0,leading_second h (scales _ ht) (second _ ht)
        direction margin bound unit⟩
    exact run.control outer tiny direction margin small ne

/-- Width is chosen after the desired direction error. The tolerance
for the line value can then be imposed independently, even if it is
much smaller than that width. -/
theorem precision (big : 1 ≤ K) {ε : ℝ} (pe : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 ≤ η → η ≤ η₀ →
    ∀ ε₁ : ℝ, 0 < ε₁ → ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
      ξ ≤ 1 ∧ 48*K^3*ξ ≤ 1 ∧ axisErr K ξ ≤ 1/2 ∧
      2*(gradErr K ξ η + axisErr K ξ) ≤ ε ∧ 3*valErr K ξ ξ ≤ ε₁ := by
  have p := zero_lt_one.trans_le (cost_bounds big).1
  refine ⟨ε/(4*cost K),by positivity,?_⟩
  intro η _ hη ε₁ p₁
  let S : Set ℝ := {ξ : ℝ | ξ < 1 ∧ 48*K^3*ξ < 1 ∧ axisErr K ξ < 1/2 ∧
      2*(gradErr K ξ η + axisErr K ξ) < ε ∧ 3*valErr K ξ ξ < ε₁}
  have ae : Continuous (axisErr K) := by
    unfold axisErr valErr gradErr dotErr
    fun_prop
  have ge : Continuous (fun ξ => 2*(gradErr K ξ η + axisErr K ξ)) := by
    unfold gradErr
    fun_prop
  have ve : Continuous (fun ξ => 3*valErr K ξ ξ) := by
    unfold valErr gradErr dotErr
    fun_prop
  have op : IsOpen S := isOpen_Iio.inter ((isOpen_lt
    (continuous_const.mul continuous_id) continuous_const).inter
    ((isOpen_lt ae continuous_const).inter
      ((isOpen_lt ge continuous_const).inter (isOpen_lt ve continuous_const))))
  have h₀ : (0:ℝ) ∈ S := by
    have le := (le_div_iff₀ (by positivity : 0 < 4*cost K)).mp hη
    simp [S,axisErr,valErr,gradErr,dotErr,p₁]
    linarith
  obtain ⟨r,pr,sub⟩ := Metric.isOpen_iff.mp op 0 h₀
  refine ⟨r/2,half_pos pr,?_⟩
  intro ξ nξ small
  have h : ξ ∈ S := by
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg nξ]
    linarith
  exact ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.1.le,h.2.2.2.2.le⟩

end Voronoi.Exponent.Local
