import Voronoi.Levels.Order
import Voronoi.Arbitrary.Radii

/-!
# Local height coordinates and their rank test
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {f g : R3 → ℝ} {u w : R3} {P : Finset R3}

noncomputable def chart (o : R3) (f g : R3 → ℝ) (x : R3) : Z := (f x,H o x,g x)

structure Box (o x : R3) (f g : R3 → ℝ) where
  cont : Continuous (chart o f g)
  solve : Z → R3
  start : solve (chart o f g x) = x
  right : ∀ᶠ z in 𝓝 (chart o f g x), chart o f g (solve z) = z ∧ ContinuousAt solve z
  left : ∀ᶠ y in 𝓝 x, solve (chart o f g y) = y

def Oblique (o x u v : R3) :=
  ∃ w, inner ℝ u w = 0 ∧ inner ℝ v w = 0 ∧ inner ℝ (x-o) w ≠ 0

def Plane (u v : R3) :=
  ∀ a b : ℝ, ∃ d : R3, inner ℝ u d = a ∧ inner ℝ v d = b

theorem plane (n : u ≠ 0) (e : inner ℝ u w = 0) (q : inner ℝ v w ≠ 0) : Plane u v := by
  intro a b
  let d := (a / inner ℝ u u) • u
  have p : inner ℝ u u ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr n)
  have f : inner ℝ u d = a := by
    unfold d
    rw [real_inner_smul_right,div_mul_cancel₀ _ p]
  exact ⟨d + ((b-inner ℝ v d) / inner ℝ v w) • w,by
    rw [inner_add_right,f,real_inner_smul_right,e,mul_zero,add_zero],by
    simp only [inner_add_right,real_inner_smul_right,div_mul_cancel₀ _ q,add_sub_cancel]⟩

theorem Plane.full (g : Plane u v) (h : Oblique o x u v)
    (a : inner ℝ u p = 0) (b : inner ℝ v p = 0) (c : inner ℝ (x-o) p = 0) : p = 0 := by
  obtain ⟨w,r,s,t⟩ := h
  let A := (innerSL ℝ u).prod ((innerSL ℝ v).prod (innerSL ℝ (x-o)))
  have onto : Function.Surjective A.toLinearMap := by
    rintro ⟨j,k,l⟩
    obtain ⟨y,d,e⟩ := g j k
    refine ⟨y + ((l - inner ℝ (x-o) y) / inner ℝ (x-o) w) • w,?_⟩
    simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
      inner_add_right,real_inner_smul_right,r,s,d,e,mul_zero,add_zero,div_mul_cancel₀ _ t,
      add_sub_cancel]
  have rank : Module.finrank ℝ R3 = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp [Module.finrank_prod]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto
  rw [map_zero]
  exact Prod.ext a (Prod.ext b c)

structure Gradient (f : R3 → ℝ) (x u : R3) : Prop where
  cont : Continuous f
  smooth : ContDiffAt ℝ 1 f x
  test : ∀ (Y : ℝ → R3) d, Y 0 = x → HasDerivAt Y d 0 →
    HasDerivAt (fun t => f (Y t)) (inner ℝ u d) 0

attribute [local fun_prop] ContDiffAt.inner

theorem box_of_gradient (a : Gradient f x u) (b : Gradient g x v)
    (ind : Plane u v) (h : Oblique o x u v) : Nonempty (Box o x f g) := by
  let F := chart o f g
  have reg : Full F x := by
    intro Y d e m n
    have q := (pair_deriv (a.test _ _ e m)
      (pair_deriv (radius_deriv m o) (b.test _ _ e m))).unique n
    rw [e] at q
    have l : 2*inner ℝ (x-o) d = 0 := congrArg (fun z : Z => z.2.1) q
    exact ind.full h (congrArg Prod.fst q) (congrArg (fun z : Z => z.2.2) q)
      (by linarith only [l])
  have cd : ContDiffAt ℝ 1 F x :=
    a.smooth.prodMk (ContDiffAt.prodMk (by unfold H; fun_prop) b.smooth)
  obtain ⟨G,eq,r,l⟩ := box_inverse (A:=ℝ) (F:=fun _ => F) (c:=0) reg
    (cd.comp (f:=Prod.snd) (0,x) contDiffAt_snd)
  refine ⟨a.cont.prodMk ((height_cont _).prodMk b.cont),G 0,eq,?_,?_⟩
  · have c : Continuous (fun z : Z => ((0:ℝ),z)) := by fun_prop
    filter_upwards [c.continuousAt.eventually r] with z q
    exact ⟨q.1,q.2.comp (f:=fun a => ((0:ℝ),a)) (x:=z) c.continuousAt⟩
  · have c : Continuous (fun y : R3 => ((0:ℝ),y)) := by fun_prop
    exact c.continuousAt.eventually l

end Voronoi.Levels
