import Ordered.Identities

/-!
# Four real, simple roots per axial pair and ordered pair of disks
-/

open Filter Function
open scoped Topology
noncomputable section
namespace FreeLines.Ordered

def delta (q t : ℝ) := Real.sqrt (2*(t-q)^2+2)
def speed (q t : ℝ) (f : Bool) := 2*(q-t) + sign f * delta q t
def start (p q : ℝ) (e f : Bool) := root (p+sign e) (speed q (p+sign e) f)

theorem delta_pos (q t : ℝ) : 0 < delta q t := by unfold delta; positivity
theorem delta_sq (q t : ℝ) : delta q t ^ 2 = 2*(t-q)^2+2 := by
  exact Real.sq_sqrt (by positivity)

theorem speed_eq (q t : ℝ) (f : Bool) :
    speed q t f + 2*(t-q) = sign f * delta q t := by unfold speed; ring

theorem speed_pos {p q : ℝ} (h : p+4 ≤ q) (e f : Bool) :
    0 < speed q (p+sign e) f := by
  let t := p+sign e
  have b : t+3 ≤ q := by unfold t; cases e <;> norm_num [sign] <;> linarith
  have hh : delta q t < 2*(q-t) := by
    apply (sq_lt_sq₀ (delta_pos q t).le (by linarith)).mp
    rw [delta_sq]
    nlinarith [sq_nonneg (q-t-3)]
  change 0 < 2*(q-t) + sign f * delta q t
  cases f <;> norm_num [sign] <;> linarith [delta_pos q t]

theorem start_zero (L x p q : ℝ) (e f : Bool) : system L x p q 0 0 0 (start p q e f) = 0 := by
  rw [system_zero]
  dsimp only [start, root]
  rw [speed_eq, mul_pow, sign_sq, add_sub_cancel_left, sign_sq, delta_sq]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp <;> ring

private theorem simple_triangular (p q : ℝ) (z : Chart)
    (ht : z.2.2.1-p ≠ 0) (hv : z.2.2.2 + 2*(z.2.2.1-q) ≠ 0) :
    Regular (fun m : Chart =>
      (2*m.1+m.2.2.1^2, 2*(m.2.1+m.2.2.1*m.2.2.2),
       2*((m.2.2.1-p)^2-1), (m.2.2.2+2*(m.2.2.1-q))^2-2*(m.2.2.1-q)^2-2)) z := by
  have I := hasFDerivAt_id (𝕜 := ℝ) z
  have du := I.fst
  have dw := I.snd.fst
  have dt := I.snd.snd.fst
  have dv := I.snd.snd.snd
  have d₁ := (du.const_mul 2).fun_add (dt.fun_mul dt)
  have d₂ := (dw.fun_add (dt.fun_mul dv)).const_mul 2
  have d₃ := (((dt.sub_const p).fun_mul (dt.sub_const p)).sub_const 1).const_mul 2
  have d₀ := dv.fun_add ((dt.sub_const q).const_mul 2)
  have d₄ := ((d₀.fun_mul d₀).fun_sub (((dt.sub_const q).fun_mul
    (dt.sub_const q)).const_mul 2)).sub_const 2
  have d := d₁.prodMk (d₂.prodMk (d₃.prodMk d₄))
  simp only [id_eq] at d
  unfold Regular
  simp only [pow_two]
  rw [d.fderiv, injective_iff_map_eq_zero]
  rintro ⟨u,w,t,v⟩ h
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Prod.mk_eq_zero] at h
  change 2*u + (z.2.2.1*t + z.2.2.1*t) = 0 ∧
    2*(w + (z.2.2.1*v + z.2.2.2*t)) = 0 ∧
    2*((z.2.2.1-p)*t+(z.2.2.1-p)*t) = 0 ∧
    (z.2.2.2+2*(z.2.2.1-q))*(v+2*t) + (z.2.2.2+2*(z.2.2.1-q))*(v+2*t) -
      2*((z.2.2.1-q)*t+(z.2.2.1-q)*t) = 0 at h
  obtain ⟨hu,hw,ht',hv'⟩ := h
  have tv : t = 0 := (mul_eq_zero.mp
    (show (z.2.2.1 - p)*t = 0 by linarith only [ht'])).resolve_left ht
  subst t
  have vv : v = 0 := (mul_eq_zero.mp
    (show (z.2.2.2 + 2*(z.2.2.1-q))*v = 0 by linarith only [hv'])).resolve_left hv
  subst v
  have uv : u = 0 := by linarith only [hu]
  have wv : w = 0 := by linarith only [hw]
  subst u w
  rfl

theorem start_regular (L x p q : ℝ) (e f : Bool) :
    Regular (system L x p q 0 0 0) (start p q e f) := by
  rw [system_zero]
  apply simple_triangular
  · simp [start, root]
  · dsimp [start,root]
    rw [speed_eq]
    exact mul_ne_zero (sign_ne _) (delta_pos _ _).ne'

/-- The two sign tests are linear inequalities on unscaled line coordinates. -/
def shear (r : ℝ) (l : Chart) : Chart :=
  (l.1,l.2.1,l.2.2.1,l.2.2.2+2*r*l.2.2.1)

def sector (p q a r : ℝ) (e f : Bool) (l : Chart) :=
  branch (a*p) (2*r*a*q) e f (shear r l)

variable {a r p q : ℝ} {e f : Bool} {z : Chart}

theorem sector.nearby (h : sector p q a r e f z) : ∀ᶠ l in 𝓝 z, sector p q a r e f l := by
  have c : Continuous (shear r) := by unfold shear; fun_prop
  exact c.continuousAt.eventually (branch.nearby h)

theorem sector.scale (ha : 0 < a) (hr : 0 < r)
    (h : sector p q 1 1 e f z) : sector p q a r e f (line a r z) := by
  unfold sector branch shear line at *
  dsimp only at *
  constructor
  · convert mul_pos ha h.1 using 1
    ring
  · convert mul_pos (mul_pos ha hr) h.2 using 1
    ring

theorem start_sector (p q : ℝ) (e f : Bool) : sector p q 1 1 e f (start p q e f) := by
  unfold sector branch shear start root
  dsimp only
  constructor
  · simp [← sq]
  · let t := p+sign e
    convert delta_pos q t using 1
    calc
      _ = sign f ^ 2 * delta q t := by unfold speed t; ring
      _ = delta q t := by rw [sign_sq, one_mul]

end FreeLines.Ordered
