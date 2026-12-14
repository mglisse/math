import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Mixed projection at one horizontal distance

The scale estimates are used in (44)–(47) of EXPONENT.md. The remaining
results verify the alternative argument in PROOF.md, (2989)–(2993).
The determinant test allows either role to have a nonzero limiting
station. The current short proof uses a parabolic arc in this step.
-/

namespace Voronoi.Exponent.Mixed

section Scale

/-- At one witness the squared-station separation fixes the sign
and size of the difference of the vertical offsets. -/
theorem offset_size {a b sa sb ea eb h k z : ℝ} (ha : 0 < a)
    (small : sa^2 ≤ a/8) (large : a ≤ sb^2) (upper : sb^2 ≤ b)
    (left : |ea| ≤ a/16) (right : |eb| ≤ a/16)
    (tie : z*h + ea + sa^2/2 = z*k + eb + sb^2/2) :
    a/4 ≤ z*(h-k) ∧ z*(h-k) ≤ b := by
  obtain ⟨l₁,l₂⟩ := abs_le.mp left
  obtain ⟨r₁,r₂⟩ := abs_le.mp right
  constructor <;> linarith [sq_nonneg sa]

/-- At the edge minimizing the difference in offsets, dropping the
nonnegative station square of the maximum-offset label gives (47). -/
theorem maximum_offset {a sa so ea eo h k top z : ℝ} (hz : 0 < z)
    (small : sa^2 ≤ a/8) (left : |ea| ≤ a/16) (other : |eo| ≤ a/16)
    (gap : a/4 ≤ z*(h-k))
    (win : z*top + eo + so^2/2 ≤ z*h + ea + sa^2/2) :
    top-k ≤ 2*(h-k) := by
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [small,(abs_le.mp left).2,(abs_le.mp other).1,gap,win,
    sq_nonneg so,sq_nonneg sa]

/-- A large station of that same opponent at the maximizing edge
bounds the maximum difference in terms of the minimum one. -/
theorem uniform_scale {a sa sb ea eb h top k z M m K : ℝ}
    (hz : 0 < z) (hK : 0 < K) (offset : h ≤ top)
    (small : sa^2 ≤ a/8) (large : a ≤ sb^2)
    (left : |ea| ≤ a/16) (right : |eb| ≤ a/16)
    (win : z*k + eb + sb^2/2 ≤ z*h + ea + sa^2/2)
    (maxgap : z*M ≤ K*a) (mingap : top-k ≤ 2*m) :
    M ≤ 8*K*m := by
  have bound : a/4 ≤ z*(top-k) := by
    linarith only [small,large,(abs_le.mp left).2,(abs_le.mp right).1,win,
      mul_le_mul_of_nonneg_left offset hz.le,sq_nonneg sa]
  have h₁ := mul_le_mul_of_nonneg_left mingap hz.le
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [maxgap,mul_le_mul_of_nonneg_left (bound.trans h₁) hK.le]

/-- The signed projected offset and intercept description in the alternative argument. -/
noncomputable def tilted (t z b h l S C : ℝ) :=
  b*t*C - b^2/2 + z*h - h^2/2 + (t*S + l*(z-h))^2/(2*(1+l^2))

/-- The smooth normalized score in (2989). -/
noncomputable def scaled (G L a s B U S C : ℝ) :=
  G*L+B*C-(B^2+(a+s*L)^2)/2+(S+U*(G-s*(a+s*L)))^2/(2*(1+s^2*U^2))

/-- The substitution uses H = t*s and p* = t*a. -/
theorem normalize (G L a B U S C : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    tilted t (G*t/s) (B*t) (t*(a+s*L)) (s*U) S C / t^2 - G*a/s =
    scaled G L a s B U S C := by
  unfold tilted scaled
  rw [mul_pow s U 2]
  field_simp
  ring

end Scale

section Tangent

/-- The two projected components after rotating the viewing direction by t. -/
noncomputable def station (s c t : ℝ) := s * Real.cos t - c * Real.sin t
noncomputable def normal (s c t : ℝ) := c * Real.cos t + s * Real.sin t

@[simp] theorem station_zero (s c : ℝ) : station s c 0 = s := by simp [station]
@[simp] theorem normal_zero (s c : ℝ) : normal s c 0 = c := by simp [normal]

theorem station_deriv (s c : ℝ) : HasDerivAt (station s c) (-c) 0 := by
  simpa [station] using
    (((Real.hasDerivAt_cos 0).const_mul s).sub ((Real.hasDerivAt_sin 0).const_mul c))

theorem normal_deriv (s c : ℝ) : HasDerivAt (normal s c) s 0 := by
  simpa [normal] using
    (((Real.hasDerivAt_cos 0).const_mul c).add ((Real.hasDerivAt_sin 0).const_mul s))

/-- The derivative of the angular variation factor along increasing
viewing angle. -/
theorem angular_deriv (s c : ℝ) :
    HasDerivAt (fun t => station s c t * normal s c t) (s^2-c^2) 0 := by
  have h := (station_deriv s c).mul (normal_deriv s c)
  convert h using 1
  simp only [station_zero,normal_zero]
  ring

/-- The curve of equality of the two limiting role maxima (50). -/
noncomputable def curve (x y u v κ t : ℝ) :=
  ((station u v t)^2 - (station x y t)^2) / (2*κ)

@[simp] theorem curve_zero (x y u v κ : ℝ) :
    curve x y u v κ 0 = (u^2-x^2)/(2*κ) := by simp [curve]

theorem curve_deriv (x y u v κ : ℝ) :
    HasDerivAt (curve x y u v κ) ((x*y-u*v)/κ) 0 := by
  have h := (((station_deriv u v).pow 2).sub ((station_deriv x y).pow 2)).div_const (2*κ)
  convert h using 1
  simp only [station_zero, Nat.cast_ofNat]
  ring

/-- The three groups in (51) are the contributions from L and angle,
offset, and slope at the limiting data. The minus sign in the rotation
parameter accounts for varying the line rather than the viewing angle. -/
theorem parameter_deriv (G L S C l m b u : ℝ) :
    HasDerivAt (fun t => scaled G (L+l*t) 0 0 (b*t) (u*t)
      (station S C (-m*t)) (normal S C (-m*t)))
      (l*G + m*S*C + b*C + u*G*S) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have st : HasDerivAt (fun t => station S C (-m*t)) ((-C)*(-m)) 0 := by
    have d := (h.const_mul (-m))
    simpa [Function.comp_def] using
      (show HasDerivAt (station S C) (-C) (-m*0) by simpa using station_deriv S C).comp 0 d
  have no : HasDerivAt (fun t => normal S C (-m*t)) (S*(-m)) 0 := by
    have d := (h.const_mul (-m))
    simpa [Function.comp_def] using
      (show HasDerivAt (normal S C) S (-m*0) by simpa using normal_deriv S C).comp 0 d
  have first := (((h.const_mul l).const_add L).const_mul G).add ((h.const_mul b).mul no)
  have second := ((h.const_mul b).pow 2).div_const 2
  have third := ((st.add ((h.const_mul u).mul_const G)).pow 2).div_const 2
  have total := (first.sub second).add third
  simp only [scaled,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,sub_zero,mul_one]
  convert total using 1
  simp only [Pi.add_apply, mul_zero,station_zero,normal_zero,Nat.cast_ofNat]
  ring

/-- Positive separation of the squared stations gives a nonzero
determinant of the two unit vectors. -/
theorem det_ne {x y u v : ℝ} (a : x^2+y^2=1) (b : u^2+v^2=1)
    (gap : x^2 < u^2) : u*y-v*x ≠ 0 := by
  have h : (u*y-v*x)*(u*y+v*x)=u^2-x^2 := by
    linear_combination u^2 * a - x^2 * b
  intro eq
  rw [eq,zero_mul] at h
  linarith

/-- The two Wronskians after eliminating G. -/
theorem signed_squares {x y u v : ℝ} (a : x^2+y^2=1) (b : u^2+v^2=1) :
    (x^2-y^2)*(u^2-x^2) - 2*x*y*(x*y-u*v) = -(u*y-v*x)^2 ∧
    (u^2-v^2)*(u^2-x^2) - 2*u*v*(x*y-u*v) = (u*y-v*x)^2 := by
  constructor
  · linear_combination x^2 * b - x^2 * a
  · linear_combination u^2 * b - u^2 * a

/-- Along the limiting equality curve the derivative of the angular
gap, evaluated at a zero, cannot vanish for either role. -/
theorem combined_simple {x y u v s c κ l m : ℝ} (a : x^2+y^2=1) (b : u^2+v^2=1)
    (gap : x^2 < u^2) (hk : 0 < κ) (unit : l^2 + m^2 = 1)
    (role : (s=x ∧ c=y) ∨ (s=u ∧ c=v))
    (zero : l*curve x y u v κ 0 + m*s*c = 0) :
    ∃ r : ℝ, r ≠ 0 ∧ HasDerivAt (fun t =>
      l*curve x y u v κ t + m*(station s c t*normal s c t)) r 0 := by
  refine ⟨l*((x*y-u*v)/κ)+m*(s^2-c^2),?_,
    ((curve_deriv x y u v κ).const_mul l).add ((angular_deriv s c).const_mul m)⟩
  have nzero := det_ne a b gap
  have pos : 0 < curve x y u v κ 0 := by
    rw [curve_zero]
    exact div_pos (sub_pos.mpr gap) (by positivity)
  have mn : m ≠ 0 := by
    intro eq
    rw [eq,zero_mul,zero_mul,add_zero] at zero
    have := (mul_eq_zero.mp zero).resolve_right pos.ne'
    rw [eq,this] at unit
    norm_num at unit
  have wr : (s^2-c^2)*(u^2-x^2)-2*s*c*(x*y-u*v) ≠ 0 := by
    rcases role with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [(signed_squares a b).1]
      exact neg_ne_zero.mpr (pow_ne_zero _ nzero)
    · rw [(signed_squares a b).2]
      exact pow_ne_zero _ nzero
  intro bad
  apply mul_ne_zero mn wr
  rw [curve_zero] at zero
  have h₀ : l*(u^2-x^2) + 2*κ*m*s*c = 0 := by
    field_simp at zero
    linarith only [zero]
  have h₁ : l*(x*y-u*v)+κ*m*(s^2-c^2) = 0 := by
    field_simp at bad
    linarith only [bad]
  apply (mul_left_cancel₀ hk.ne')
  linear_combination (u^2-x^2)*h₁ - (x*y-u*v)*h₀

theorem offset_simple {s c : ℝ} (unit : s^2+c^2=1) (zero : normal s c 0 = 0) :
    ∃ r : ℝ, r ≠ 0 ∧ HasDerivAt (normal s c) r 0 := by
  simp only [normal_zero] at zero
  exact ⟨s,by rintro rfl; rw [zero] at unit; norm_num at unit,normal_deriv _ _⟩

theorem slope_simple {s c : ℝ} {G : ℝ → ℝ} {dG : ℝ}
    (unit : s^2+c^2=1) (hp : 0 < G 0) (hg : HasDerivAt G dG 0)
    (zero : G 0 * station s c 0 = 0) :
    ∃ r : ℝ, r ≠ 0 ∧ HasDerivAt (fun t => G t * station s c t) r 0 := by
  have zs := (mul_eq_zero.mp zero).resolve_left hp.ne'
  have sn : s = 0 := by simpa using zs
  have cn : c ≠ 0 := by
    intro h
    rw [sn,h] at unit
    norm_num at unit
  refine ⟨_,?_,hg.mul (station_deriv s c)⟩
  rw [zs,mul_zero,zero_add]
  exact mul_ne_zero hp.ne' (neg_ne_zero.mpr cn)

end Tangent

end Voronoi.Exponent.Mixed
