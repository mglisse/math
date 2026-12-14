import FreeLines.Scaling
import FreeLines.Persistence

/-!
# Four simple limiting roots
-/

open Filter Function
open scoped Topology

noncomputable section
namespace FreeLines

def sign (e : Bool) : ℝ := if e then 1 else -1

@[simp] theorem sign_sq (e : Bool) : sign e ^ 2 = 1 := by cases e <;> norm_num [sign]
@[simp] theorem sign_ne (e : Bool) : sign e ≠ 0 := by cases e <;> norm_num [sign]

def root (t v : ℝ) : Chart := (-t^2/2, -(t*v), t, v)

theorem root_zero (L x r p q : ℝ) (e f : Bool) :
    normalized L x r p q 0 (root (p+sign e) (q+sign f)) = 0 := by
  rw [normalized_zero]
  simp only [root, add_sub_cancel_left, sign_sq]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp <;> ring

private theorem simple_triangular (p q : ℝ) (z : Chart)
    (ht : z.2.2.1 - p ≠ 0) (hv : z.2.2.2 - q ≠ 0) :
    Regular (fun m : Chart =>
      (2*m.1+m.2.2.1^2, 2*(m.2.1+m.2.2.1*m.2.2.2),
       2*((m.2.2.1-p)^2-1), (m.2.2.2-q)^2-1)) z := by
  have I := hasFDerivAt_id (𝕜 := ℝ) z
  have du := I.fst
  have dw := I.snd.fst
  have dt := I.snd.snd.fst
  have dv := I.snd.snd.snd
  have d₁ := (du.const_mul 2).fun_add (dt.fun_mul dt)
  have d₂ := (dw.fun_add (dt.fun_mul dv)).const_mul 2
  have d₃ := ((((dt.sub_const p).fun_mul (dt.sub_const p))).sub_const 1).const_mul 2
  have d₄ := ((dv.sub_const q).fun_mul (dv.sub_const q)).sub_const 1
  have d := d₁.prodMk (d₂.prodMk (d₃.prodMk d₄))
  simp only [id_eq] at d
  unfold Regular
  simp only [pow_two]
  rw [d.fderiv, injective_iff_map_eq_zero]
  rintro ⟨u,w,t,v⟩ h
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul,
    Prod.mk_eq_zero] at h
  change 2*u + (z.2.2.1*t + z.2.2.1*t) = 0 ∧
    2*(w + (z.2.2.1*v + z.2.2.2*t)) = 0 ∧
    2*((z.2.2.1-p)*t+(z.2.2.1-p)*t) = 0 ∧
    (z.2.2.2-q)*v+(z.2.2.2-q)*v = 0 at h
  obtain ⟨hu,hw,ht',hv'⟩ := h
  have tv : t = 0 := (mul_eq_zero.mp
    (show (z.2.2.1 - p)*t = 0 by linarith only [ht'])).resolve_left ht
  have vv : v = 0 := (mul_eq_zero.mp
    (show (z.2.2.2 - q)*v = 0 by linarith only [hv'])).resolve_left hv
  subst t v
  have uv : u = 0 := by linarith only [hu]
  have wv : w = 0 := by linarith only [hw]
  subst u w
  rfl

theorem root_regular (L x r p q : ℝ) (e f : Bool) :
    Regular (normalized L x r p q 0) (root (p+sign e) (q+sign f)) := by
  rw [normalized_zero]
  exact simple_triangular _ _ _ (by simp [root]) (by simp [root])

theorem leftTerm_smooth (r p : ℝ) : ContDiff ℝ 1 (uncurry (leftTerm r p)) := by
  unfold uncurry leftTerm closeTerm
  fun_prop

theorem farTerm_smooth (q : ℝ) : ContDiff ℝ 1 (uncurry (farTerm q)) := by
  unfold uncurry farTerm test
  fun_prop

theorem normalized_smooth (L x r p q : ℝ) : ContDiff ℝ 1 (uncurry (normalized L x r p q)) := by
  have a : ContDiff ℝ 1 (uncurry (axial x)) := by unfold uncurry axial closeTerm; fun_prop
  have d : ContDiff ℝ 1 (uncurry (difference x (x+L))) := by unfold uncurry difference; fun_prop
  exact a.prodMk (d.prodMk (((leftTerm_smooth r p).add a).prodMk (farTerm_smooth q)))

end FreeLines
