import Voronoi.Exponent.Grouping
import Voronoi.Exponent.Similarity

/-!
# Passing (23) from one supporting role to all the others

The same grouping applies to physical feet and to the unit residuals.
Their spreads are bounded by the contact diameter and by the ratio of
that diameter to the radius, respectively.
-/

namespace Voronoi.Exponent

open Finset

namespace Grouping

variable {ι E β : Type*} [MetricSpace E] {A : Finset ι} {x : ι → E} {i j : ι}
variable {a : ι → ℝ} {g : ι → ι} {c : ι → β} {d M l : ℝ} {y : E}

theorem Groups.outer (G : Groups A x a g c)
    (hi : i ∈ A) (hj : j ∈ A) (eq : c i = c j) (ne : g i ≠ g j)
    (len : l = dist (x (g i)) (x (g j))) (width : a i = M*d) (large : 100 ≤ M)
    (spread : dist y (x i) ≤ d) :
    M*d ≤ 4*l ∧ 9*l/10 ≤ dist y (x (g j)) ∧ dist y (x (g j)) ≤ 11*l/10 := by
  obtain ⟨v,w⟩ := G.apart i hi j hj eq ne
  rw [← len,width] at v
  rw [← len] at w
  have dp := dist_nonneg.trans spread
  have near : dist y (x (g i)) ≤ l/10 := by
    linarith only [v,w,spread,dist_triangle y (x i) (x (g i)),mul_le_mul_of_nonneg_right large dp,
      dp,show 0 ≤ dist (x i) (x (g i)) from dist_nonneg]
  refine ⟨v,?_,?_⟩
  · linarith only [len,near,dist_triangle_left (x (g i)) (x (g j)) y]
  · linarith only [len,near,dist_triangle y (x (g i)) (x (g j))]

theorem Groups.terminal (G : Groups A x a g c)
    (hi : i ∈ A) (width : a i = M*d) (spread : dist y (x i) ≤ d) :
    dist y (x (g i)) ≤ (2*M+1)*d := by
  have w := G.close i hi
  rw [width] at w
  linarith only [spread,w,dist_triangle y (x i) (x (g i))]

end Grouping

namespace Site

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X N : E} {r : ℝ}

noncomputable def normal (i : Site E) (X : E) (r : ℝ) := r⁻¹ • i.residual X

theorem unit_normal {i : Site E} (hr : 0 < r) (tie : ‖i.residual X‖ = r) :
    ‖i.normal X r‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),tie,inv_mul_cancel₀ hr.ne']

theorem spread (i j : Site E) (X : E) (hr : 0 < r) :
    dist (i.normal X r) (j.normal X r) = dist (i.foot X) (j.foot X)/r := by
  rw [normal,normal,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    residual,residual,sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm,div_eq_inv_mul]

theorem normal_offset (i : Site E) (X N : E) (hr : 0 < r) :
    ‖i.residual X-r • N‖ = r * dist (i.normal X r) N := by
  rw [dist_eq_norm,← show ‖r • (i.normal X r-N)‖ = r*‖i.normal X r-N‖ by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr],smul_sub,normal,smul_smul,
    mul_inv_cancel₀ hr.ne',one_smul]

theorem translated (i : Site E) (X O : E) :
    ‖(i.inUnits O 1).foot (X-O)‖ = dist (i.foot X) O := by
  simpa only [moved,inv_one,one_smul,dist_eq_norm] using congrArg norm (i.inUnits_foot O 1 X)

end Site

namespace Grouping

variable {ι E β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Finset ι} {x : ι → E} {i j : ι} {a : ι → ℝ} {g : ι → ι} {c : ι → β}
variable {d M l r : ℝ} {X : E} {u v : Site E}

theorem Groups.foot_outer (G : Groups A x a g c)
    (hi : i ∈ A) (hj : j ∈ A) (eq : c i = c j) (ne : g i ≠ g j)
    (len : l = dist (x (g i)) (x (g j))) (width : a i = 100*d)
    (spread : dist (v.foot X) (x i) ≤ d) :
    l/2 ≤ dist (v.foot X) (x (g j)) ∧ dist (v.foot X) (x (g j)) ≤ 2*l := by
  obtain ⟨_,u,v⟩ := G.outer hi hj eq ne len width le_rfl spread
  have p := show 0 ≤ l from len.symm ▸ dist_nonneg
  constructor <;> linarith

theorem Groups.foot_inner (G : Groups A x a g c) (hi : i ∈ A)
    (width : a i = 100*d) (spread : dist (v.foot X) (x i) ≤ d) :
    ‖(v.inUnits (x (g i)) 1).foot (X-x (g i))‖ ≤ 201*d := by
  rw [Site.translated]
  linarith only [G.terminal hi width spread]

theorem Groups.normal_outer (G : Groups A x a g c)
    (hi : i ∈ A) (hj : j ∈ A) (eq : c i = c j) (ne : g i ≠ g j)
    (len : l = dist (x (g i)) (x (g j))) (width : a i = M*(d/r)) (large : 100 ≤ M)
    (hr : 0 < r) (head : x i = u.normal X r) (spread : dist (v.foot X) (u.foot X) ≤ d) :
    M*d ≤ 4*r*l ∧ 9*r*l/10 ≤ ‖v.residual X-r • x (g j)‖ ∧
      ‖v.residual X-r • x (g j)‖ ≤ 11*r*l/10 := by
  have z : dist (v.normal X r) (x i) ≤ d/r := by
    rw [head,Site.spread _ _ _ hr]
    exact div_le_div_of_nonneg_right spread hr.le
  obtain ⟨e,b,t⟩ := G.outer hi hj eq ne len width large z
  rw [← mul_div_assoc,div_le_iff₀ hr] at e
  rw [Site.normal_offset _ _ _ hr]
  exact ⟨by linarith only [e],by linarith only [mul_le_mul_of_nonneg_left b hr.le],
    by linarith only [mul_le_mul_of_nonneg_left t hr.le]⟩

theorem Groups.normal_inner (G : Groups A x a g c) (hi : i ∈ A)
    (width : a i = M*(d/r)) (hr : 0 < r)
    (head : x i = u.normal X r) (spread : dist (v.foot X) (u.foot X) ≤ d) :
    ‖v.residual X-r • x (g i)‖ ≤ (2*M+1)*d := by
  have z : dist (v.normal X r) (x i) ≤ d/r := by
    rw [head,Site.spread _ _ _ hr]
    exact div_le_div_of_nonneg_right spread hr.le
  have h := G.terminal hi width z
  rw [← mul_div_assoc,le_div_iff₀ hr,mul_comm _ r] at h
  rwa [Site.normal_offset _ _ _ hr]

end Grouping

end Voronoi.Exponent
