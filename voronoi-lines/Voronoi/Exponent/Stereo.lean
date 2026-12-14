import Voronoi.Exponent.PlaneModel
import Voronoi.Exponent.Axes

/-!
# Plane projection of a weak drawing on a punctured sphere

Use the orthonormal frame of the geometric tests, with the
omitted point chosen as vertical axis.
-/

namespace Voronoi.Exponent

open Set

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

open Submodule

variable (f : Frame E) {X Y N : E}

include f in
theorem vertical (unit : ‖N‖ = 1) : ∃ g : Frame E, g.N = N :=
  ⟨f.map (ℝ ∙ (f.N-N))ᗮ.reflection,reflection_sub (f.normN.trans unit.symm)⟩

noncomputable def stereo (X : E) : ℝ × ℝ :=
  (inner ℝ X f.T / (1-inner ℝ X f.N),inner ℝ X f.e / (1-inner ℝ X f.N))

theorem denom (h : ‖X‖ = 1) (away : X ≠ f.N) : 1-inner ℝ X f.N ≠ 0 := by
  have n := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr away))
  rw [norm_sub_sq_real,h,f.normN] at n
  exact ne_of_gt (by linarith)

theorem stereo_norm (h : ‖X‖ = 1) (away : X ≠ f.N) :
    (f.stereo X).1^2 + (f.stereo X).2^2 =
    (1+inner ℝ X f.N)/(1-inner ℝ X f.N) := by
  have sq : (inner ℝ X f.N)^2+(inner ℝ X f.T)^2+(inner ℝ X f.e)^2 = 1 := by
    have d := congrArg (fun y => inner ℝ X y) (f.split X)
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h] at d
    linarith only [d]
  have nz := f.denom h away
  simp only [stereo,div_pow,← add_div]
  field_simp
  linarith only [sq]

theorem stereo_inj (a : ‖X‖ = 1) (b : X ≠ f.N) (c : ‖Y‖ = 1) (d : Y ≠ f.N)
    (eq : f.stereo X = f.stereo Y) : X = Y := by
  have p := f.stereo_norm a b
  rw [eq,f.stereo_norm c d,div_eq_div_iff (f.denom c d) (f.denom a b)] at p
  have h : inner ℝ X f.N = inner ℝ Y f.N := by linarith only [p]
  simp only [stereo,h,Prod.mk.injEq,div_left_inj' (f.denom c d)] at eq
  have s := f.split X
  rw [h,eq.1,eq.2] at s
  exact s.trans (f.split Y).symm

theorem stereo_cont : ContinuousOn f.stereo {x | ‖x‖ = 1 ∧ x ≠ f.N} := by
  have c (u : E) : Continuous (fun x => inner ℝ x u) := continuous_id.inner continuous_const
  have g : Continuous (fun x => 1-inner ℝ x f.N) := continuous_const.sub (c f.N)
  have nz : ∀ x ∈ {x | ‖x‖ = 1 ∧ x ≠ f.N}, 1-inner ℝ x f.N ≠ 0 :=
    fun _ e => f.denom e.1 e.2
  exact ((c f.T).continuousOn.div g.continuousOn nz).prodMk
    ((c f.e).continuousOn.div g.continuousOn nz)

end Frame

namespace Plane.GraphImage

variable {G : α → α → Prop} {V : Finset α} {N : E}

theorem punctured (s : GraphImage G V E) (f : Frame E) (unit : ‖N‖ = 1)
    (sphere : ∀ x ∈ s.drawn V, ‖x‖ = 1 ∧ x ≠ N) :
    Nonempty (GraphImage G V ℂ) := by
  obtain ⟨g,eq⟩ := f.vertical unit
  subst N
  refine ⟨s.project (Complex.equivRealProdCLM.symm ∘ g.stereo)
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (g.stereo_cont.mono (fun x hx => sphere x hx))) ?_⟩
  intro x hx y hy same
  exact g.stereo_inj (sphere _ hx).1 (sphere _ hx).2 (sphere _ hy).1 (sphere _ hy).2
    (Complex.equivRealProdCLM.symm.injective same)

end Plane.GraphImage
end Voronoi.Exponent
