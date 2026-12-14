import Voronoi.Exponent.LocalOrder
import Voronoi.Exponent.Box

/-!
# Affine coordinates for the local crossing test

The t and y axes in (20) need not be orthogonal. Their separation
controls the rates in the two coordinates. Here f.N is the reference
residual direction, while s.N is the vertical of the rescaling.
-/

namespace Voronoi.Exponent.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {a b : ℝ} {T : E}

noncomputable def disp (f : Frame E) (T : E) (t y x : ℝ) := t • T + y • f.N + x • f.e

theorem read_R (h : Transverse f T a b) (t y x : ℝ) :
    inner ℝ f.T (disp f T t y x) = t*a := by
  simp [disp,h.eq,inner_add_right,real_inner_smul_right,f.normT,f.Te]

theorem read_N (h : Transverse f T a b) (t y x : ℝ) :
    inner ℝ f.N (disp f T t y x) = t*b+y := by
  simp [disp,h.eq,inner_add_right,real_inner_smul_right,f.normN,f.Ne,f.NT]

theorem read_e (h : Transverse f T a b) (t y x : ℝ) :
    inner ℝ f.e (disp f T t y x) = x := by
  simp [disp,h.eq,inner_add_right,real_inner_smul_right,f.norme]

theorem read_all (h : Transverse f T a b) (Z : E) :
    disp f T (a⁻¹*inner ℝ f.T Z) (inner ℝ f.N Z - b*(a⁻¹*inner ℝ f.T Z))
      (inner ℝ f.e Z) = Z := by
  let t := a⁻¹ * inner ℝ f.T Z
  have ta : t*a = inner ℝ Z f.T := by
    unfold t
    rw [real_inner_comm Z f.T]
    have p := h.pos
    field_simp
  have split := f.split Z
  rw [← ta,real_inner_comm f.N Z,real_inner_comm f.e Z] at split
  change disp f T t (inner ℝ f.N Z - b*t) (inner ℝ f.e Z) = Z
  apply Eq.trans _ split.symm
  rw [disp,h.eq]
  module

noncomputable def along (s : Scale E) (f : Frame E) (a : ℝ) : E →L[ℝ] ℝ :=
  a⁻¹ • (innerSL ℝ f.T).comp s.chart
noncomputable def rise (s : Scale E) (f : Frame E) (a b : ℝ) : E →L[ℝ] ℝ :=
  (innerSL ℝ f.N).comp s.chart - b • along s f a
noncomputable def across (s : Scale E) (f : Frame E) : E →L[ℝ] ℝ :=
  (innerSL ℝ f.e).comp s.chart

theorem along_apply (s : Scale E) (f : Frame E) (a : ℝ) (Z : E) :
    along s f a Z = a⁻¹ * inner ℝ f.T (s.chart Z) := rfl
theorem rise_apply (s : Scale E) (f : Frame E) (a b : ℝ) (Z : E) :
    rise s f a b Z = inner ℝ f.N (s.chart Z) - b*along s f a Z := rfl
theorem across_apply (s : Scale E) (f : Frame E) (Z : E) :
    across s f Z = inner ℝ f.e (s.chart Z) := rfl

noncomputable def affine (s : Scale E) (O : E) (h : Transverse f T a b) : Box E where
  O := s.physical O
  t := along s f a
  y := rise s f a b
  x := across s f
  point := fun t y x => s.physical (O + disp f T t y x)
  readT := by
    intro t y x
    rw [along_apply,← map_sub,add_sub_cancel_left,s.chart_physical,read_R h]
    have p := h.pos
    field_simp
  readY := by
    intro t y x
    rw [rise_apply,along_apply,← map_sub,add_sub_cancel_left,s.chart_physical,read_R h,read_N h]
    have eq : a⁻¹*(t*a) = t := by have p := h.pos; field_simp
    rw [eq]
    ring
  readX := by
    intro t y x
    rw [across_apply,← map_sub,add_sub_cancel_left,s.chart_physical,read_e h]
  recover := by
    intro Z
    rw [rise_apply,along_apply,across_apply,read_all h,map_sub,s.chart_physical,
      add_sub_cancel,s.physical_chart]

theorem to_tube {K η t y x : ℝ} (f : Frame E) (T : E)
    (pt : 0 < t) (hy : |y| ≤ K*t) (hx : |x| ≤ η*t) :
    ∃ Z : E, Tube f.N T K η Z ∧ disp f T t y x = t • Z := by
  refine ⟨T + (y/t) • f.N + (x/t) • f.e,⟨y/t,(x/t) • f.e,?_,?_,rfl⟩,?_⟩
  · rw [abs_div,abs_of_pos pt]
    exact (div_le_iff₀ pt).mpr hy
  · rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos pt,f.norme,mul_one]
    exact (div_le_iff₀ pt).mpr hx
  · rw [disp,smul_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ pt.ne',
      mul_div_cancel₀ _ pt.ne']

end Voronoi.Exponent.Local
