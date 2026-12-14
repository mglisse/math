import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Geometry of the score and the middle bisector

Sites are entire lines given by a unit direction and the foot from
the origin. The analytic statements in this file hold in every real
inner product space.
-/

namespace Voronoi.Exponent

/-- A line with its orthogonal foot from the origin. -/
structure Site (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  p : E
  u : E
  unit : ‖u‖ = 1
  orth : inner ℝ p u = 0

namespace Site

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def atStation (i : Site E) (s : ℝ) : E := i.p + s • i.u
noncomputable def station (i : Site E) (X : E) : ℝ := inner ℝ i.u X
noncomputable def foot (i : Site E) (X : E) : E := i.atStation (i.station X)
noncomputable def residual (i : Site E) (X : E) : E := X - i.foot X
noncomputable def score (i : Site E) (X : E) : ℝ :=
  inner ℝ i.p X - ‖i.p‖^2/2 + (i.station X)^2/2

@[simp] theorem direction_sq (i : Site E) : inner ℝ i.u i.u = 1 := by
  rw [real_inner_self_eq_norm_sq,i.unit,one_pow]

@[simp] theorem direction_orth (i : Site E) : inner ℝ i.u i.p = 0 := by
  rw [real_inner_comm,i.orth]

@[simp] theorem station_at (i : Site E) (s : ℝ) :
    i.station (i.atStation s) = s := by
  simp [station,atStation,inner_add_right,real_inner_smul_right,i.unit]

@[simp] theorem residual_orth (i : Site E) (X : E) :
    inner ℝ i.u (i.residual X) = 0 := by
  change i.station (X-i.atStation (i.station X)) = 0
  rw [show i.station (X-i.atStation (i.station X)) =
      i.station X - i.station (i.atStation (i.station X)) by
    exact inner_sub_right _ _ _]
  rw [station_at,sub_self]

theorem station_norm (i : Site E) (s : ℝ) : ‖i.atStation s‖^2 = ‖i.p‖^2+s^2 := by
  rw [atStation,norm_add_sq_real,real_inner_smul_right,i.orth,norm_smul,
    Real.norm_eq_abs,i.unit,mul_one,sq_abs]
  ring

theorem power_at (i : Site E) (X : E) (s : ℝ) :
    inner ℝ X (i.atStation s)-‖i.atStation s‖^2/2 =
      i.score X-(s-i.station X)^2/2 := by
  rw [station_norm,atStation,inner_add_right,real_inner_smul_right,
    real_inner_comm i.p X,real_inner_comm i.u X]
  unfold score station
  ring

theorem power (i : Site E) (X : E) :
    inner ℝ X (i.foot X)-‖i.foot X‖^2/2 = i.score X := by
  simp [foot,power_at]

theorem distance_decomposition (i : Site E) (X : E) (s : ℝ) :
    ‖X-i.atStation s‖^2 = ‖X‖^2 - 2*i.score X + (s-i.station X)^2 := by
  rw [norm_sub_sq_real]
  linarith only [i.power_at X s]

theorem distance (i : Site E) (X : E) :
    ‖i.residual X‖^2 = ‖X‖^2 - 2*i.score X := by
  simp [residual,foot,distance_decomposition]

theorem closest (i : Site E) (X : E) (s : ℝ) :
    ‖i.residual X‖^2 ≤ ‖X-i.atStation s‖^2 := by
  rw [distance,distance_decomposition]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem eq_closest (i : Site E) (X : E) (s : ℝ)
    (tie : ‖X-i.atStation s‖^2 = ‖i.residual X‖^2) : i.atStation s = i.foot X := by
  rw [distance,distance_decomposition] at tie
  have eq : (s-i.station X)^2 = 0 := by linarith
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp eq)]
  rfl

theorem gap (i j : Site E) (X : E) :
    i.score X - j.score X =
      inner ℝ (i.foot X-j.foot X) (i.residual X+j.residual X)/2 := by
  have h : i.foot X-j.foot X = j.residual X-i.residual X := by
    unfold residual
    abel
  rw [h,inner_sub_left, inner_add_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm (j.residual X) (i.residual X),distance,distance]
  ring

theorem tie_dot (i j : Site E) (X : E) (tie : i.score X = j.score X) :
    inner ℝ (i.foot X - j.foot X) (i.residual X) =
        -(‖i.foot X-j.foot X‖^2)/2 := by
  have h : i.foot X-j.foot X = j.residual X-i.residual X := by
    unfold residual
    abel
  rw [h,inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    distance,distance,tie]
  ring

theorem score_deriv (i : Site E) {f : ℝ → E} {t : ℝ} {w : E}
    (h : HasDerivAt f w t) :
    HasDerivAt (fun s => i.score (f s)) (inner ℝ (i.foot (f t)) w) t := by
  have p := HasDerivAt.inner ℝ (hasDerivAt_const t i.p) h
  have u := HasDerivAt.inner ℝ (hasDerivAt_const t i.u) h
  have score := (p.sub_const (‖i.p‖^2/2)).add ((u.pow 2).div_const 2)
  convert score using 1
  simp [foot,atStation,station,inner_add_left,real_inner_smul_left]
  ring

theorem gap_deriv (i j : Site E) {f : ℝ → E} {t : ℝ} {w : E}
    (h : HasDerivAt f w t) :
    HasDerivAt (fun s => i.score (f s)-j.score (f s))
      (inner ℝ (i.foot (f t)-j.foot (f t)) w) t := by
  rw [inner_sub_left]
  exact (i.score_deriv h).sub (j.score_deriv h)

end Site

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def field (b c : Site E) (X : E) : E := b.residual X + c.residual X

/-- An integral curve of the affine residual-sum field. -/
def Solves (b c : Site E) (f : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt f (field b c (f t)) t

/-- The gap along the field satisfies an exact scalar differential
equation, so there is no need to assume invariance of the bisector. -/
theorem gap_ode {b c : Site E} {f : ℝ → E} (h : Solves b c f) (t : ℝ) :
    HasDerivAt (fun s => b.score (f s)-c.score (f s))
      (2*(b.score (f t)-c.score (f t))) t := by
  convert b.gap_deriv c (h t) using 1
  rw [b.gap c (f t)]
  unfold field
  ring

theorem stays {b c : Site E} {f : ℝ → E} (h : Solves b c f)
    {t₀ : ℝ} (tie : b.score (f t₀) = c.score (f t₀)) (t : ℝ) :
    b.score (f t) = c.score (f t) := by
  let g (s : ℝ) := (b.score (f s)-c.score (f s))*Real.exp (-2*s)
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have e := ((hasDerivAt_id' s).const_mul (-2)).exp
    convert (gap_ode h s).mul e using 1
    ring
  have eq := is_const_of_deriv_eq_zero
    (show Differentiable ℝ g from fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t t₀
  unfold g at eq
  rw [tie,sub_self,zero_mul] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (Real.exp_pos _).ne')

/-- The derivative of an outside comparison at a triple tie is the
physical inner product in (8). -/
theorem outside {b c : Site E} {f : ℝ → E} (h : Solves b c f) (i : Site E)
    {t : ℝ} (tie : i.score (f t) = b.score (f t)) :
    HasDerivAt (fun s => i.score (f s) - b.score (f s))
      (inner ℝ (i.foot (f t)-b.foot (f t)) (i.foot (f t)-c.foot (f t))) t := by
  convert i.gap_deriv b (h t) using 1
  have first : i.foot (f t)-b.foot (f t) = b.residual (f t)-i.residual (f t) := by
    unfold Site.residual
    abel
  have second : i.foot (f t)-c.foot (f t) = c.residual (f t)-i.residual (f t) := by
    unfold Site.residual
    abel
  rw [first,second,field]
  simp only [inner_sub_left,inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_comm (i.residual (f t)) (b.residual (f t)),Site.distance,tie]
  ring

section Existence

/-- Linear part of the affine velocity. -/
noncomputable def linear (b c : Site E) (w : E) : E :=
  (2:ℝ) • w - (inner ℝ b.u w) • b.u - (inner ℝ c.u w) • c.u

theorem affine_add (b c : Site E) (X w : E) (t : ℝ) :
    field b c (X + t • w) = field b c X + t • linear b c w := by
  unfold field Site.residual Site.foot Site.atStation Site.station linear
  simp only [inner_add_right,real_inner_smul_right]
  module

theorem linear_smul (b c : Site E) (w : E) (t : ℝ) :
    linear b c (t • w) = t • linear b c w := by
  unfold linear
  rw [real_inner_smul_right,real_inner_smul_right]
  module

theorem eigen_sum (b c : Site E) :
    linear b c (b.u+c.u) = (1-inner ℝ b.u c.u) • (b.u+c.u) := by
  unfold linear
  rw [inner_add_right,inner_add_right,Site.direction_sq,Site.direction_sq,
    real_inner_comm b.u c.u]
  module

theorem eigen_diff (b c : Site E) :
    linear b c (b.u-c.u) = (1+inner ℝ b.u c.u) • (b.u-c.u) := by
  unfold linear
  rw [inner_sub_right,inner_sub_right,Site.direction_sq,Site.direction_sq,
    real_inner_comm b.u c.u]
  module

/-- Split the initial velocity into the two angular eigenvectors and
a vector orthogonal to the span of both directions. -/
theorem split (b c : Site E) (w : E) (lo : -1 < inner ℝ b.u c.u)
    (hi : inner ℝ b.u c.u < 1) :
    ∃ x y z : E, w = x+y+z ∧
      linear b c x = (1-inner ℝ b.u c.u) • x ∧
      linear b c y = (1+inner ℝ b.u c.u) • y ∧
      linear b c z = (2:ℝ) • z := by
  let k := inner ℝ b.u c.u
  let p := (inner ℝ b.u w + inner ℝ c.u w) / (2*(1+k))
  let m := (inner ℝ b.u w - inner ℝ c.u w) / (2*(1-k))
  let x := p • (b.u+c.u)
  let y := m • (b.u-c.u)
  let z := w - x - y
  have hp : p*(1+k) = (inner ℝ b.u w + inner ℝ c.u w)/2 := by
    have h : 0 < 1+k := by unfold k; linarith
    unfold p
    field_simp
  have hm : m*(1-k) = (inner ℝ b.u w - inner ℝ c.u w)/2 := by
    have h : 0 < 1-k := by unfold k; linarith
    unfold m
    field_simp
  have hz₁ : inner ℝ b.u z = 0 := by
    unfold z x y
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      inner_add_right,inner_sub_right,Site.direction_sq]
    unfold k at hp hm
    linarith
  have hz₂ : inner ℝ c.u z = 0 := by
    unfold z x y
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      inner_add_right,inner_sub_right,Site.direction_sq,real_inner_comm b.u c.u]
    unfold k at hp hm
    linarith
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · unfold z
    abel
  · unfold x
    rw [linear_smul,eigen_sum,smul_comm p]
  · unfold y
    rw [linear_smul,eigen_diff,smul_comm m]
  · rw [linear,hz₁,hz₂,zero_smul,zero_smul,sub_zero,sub_zero]

noncomputable def factor (r t : ℝ) : ℝ := (Real.exp (r*t)-1)/r

theorem factor_deriv {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (factor r) (1+factor r t*r) t := by
  have h := ((((hasDerivAt_id' t).const_mul r).exp).sub_const 1).div_const r
  convert h using 1
  unfold factor
  field_simp
  ring

/-- Explicit global existence, including the case of orthogonal
directions. The two end cases of parallel directions are excluded. -/
theorem exists_flow (b c : Site E) (X : E)
    (lo : -1 < inner ℝ b.u c.u) (hi : inner ℝ b.u c.u < 1) :
    ∃ f : ℝ → E, f 0 = X ∧ Solves b c f := by
  obtain ⟨x,y,z,hx,ex,ey,ez⟩ := split b c (field b c X) lo hi
  let r := 1-inner ℝ b.u c.u
  let s := 1+inner ℝ b.u c.u
  have hr : 0 < r := by unfold r; linarith
  have hs : 0 < s := by unfold s; linarith
  refine ⟨fun t => X + factor r t • x + factor s t • y + factor 2 t • z,?_,?_⟩
  · simp [factor]
  intro t
  have first := ((factor_deriv hr t).smul_const x).const_add X
  have second := (factor_deriv hs t).smul_const y
  have third := (factor_deriv (by norm_num : (0:ℝ)<2) t).smul_const z
  convert (first.add second).add third using 1
  rw [affine_add,affine_add,affine_add,hx,ex,ey,ez]
  unfold r s
  module

end Existence

end Flow

end Voronoi.Exponent
