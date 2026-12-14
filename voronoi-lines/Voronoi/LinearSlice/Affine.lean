import Voronoi.LinearSlice.View

/-!
# Affine comparisons with a line at the height of a chord point
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}

def mix (t : ℝ) (P Q : R3) := (1-t) • P + t • Q

def lin (t x y : ℝ) := (1-t)*x + t*y

theorem lin_lt {x y u v : ℝ} (m : t ∈ Icc (0:ℝ) 1) (a : x < u) (b : y < v) :
    lin t x y < lin t u v := by
  rcases m.1.eq_or_lt with e|e
  · simp [← e,lin,a]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a.le (sub_nonneg.mpr m.2))
    (mul_lt_mul_of_pos_left b e)

theorem weight {x y : ℝ} (a : x ≤ z) (b : z ≤ y) :
    ∃ t ∈ Icc (0:ℝ) 1, lin t x y = z := by
  rcases (a.trans b).eq_or_lt with e|e
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [lin,a.antisymm (b.trans e.ge)]⟩
  have p := sub_pos.mpr e
  refine ⟨(z-x)/(y-x),⟨div_nonneg (sub_nonneg.mpr a) p.le,
    (div_le_one p).mpr (sub_le_sub_right b _)⟩,?_⟩
  unfold lin
  field_simp
  ring

namespace View

theorem loc_linear (f : View) (M : Site R3) (z H t : ℝ) :
    (f.loc M (lin t z H)).re = lin t (f.loc M z).re (f.loc M H).re := by
  simp only [loc,xy,place,Site.atStation,inner_add_left,real_inner_smul_left,lin]
  ring

theorem between {M N : Site R3} (a : z ≤ t) (b : t ≤ H)
    (l : (f.loc M z).re < (f.loc N z).re) (r : (f.loc M H).re < (f.loc N H).re) :
    (f.loc M t).re < (f.loc N t).re := by
  obtain ⟨k,e,rfl⟩ := weight a b
  rw [loc_linear,loc_linear]
  exact lin_lt e l r

theorem mix_z (f : View) (t : ℝ) (P Q : R3) : f.Z (mix t P Q) = lin t (f.Z P) (f.Z Q) := by
  simp only [mix,Z,lin,inner_add_left,real_inner_smul_left]

theorem mix_x (f : View) (M : Site R3) (t : ℝ) (P Q : R3) :
    f.dx M (mix t P Q) = lin t (f.dx M P) (f.dx M Q) := by
  simp only [dx,Z,loc,xy,mix,inner_add_left,real_inner_smul_left,place,Site.atStation,lin]
  ring

theorem mix_y (f : View) (M : Site R3) (t : ℝ) (P Q : R3) :
    f.dy M (mix t P Q) = lin t (f.dy M P) (f.dy M Q) := by
  simp only [dy,Z,loc,xy,mix,inner_add_left,real_inner_smul_left,place,Site.atStation,lin]
  ring

def det (f : View) (M : Site R3) (P Q : R3) :=
  f.dx M Q * f.dy M P - f.dx M P * f.dy M Q

/-- At the vertical through M the sign of the determinant gives the
side. There is no division by a chord length in the sign test. -/
theorem det_at (e : f.dx M (mix t P Q) = 0) :
    f.det M P Q = (f.dx M Q - f.dx M P)*f.dy M (mix t P Q) := by
  rw [mix_y]
  rw [mix_x] at e
  unfold det lin at *
  linear_combination (f.dy M P - f.dy M Q) * e

end View

end
end Voronoi.LinearSlice
