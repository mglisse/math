import Voronoi.Departure.Regular

/-!
# Direction estimates measured against the travel multiplier
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j h l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

namespace Book.Valid

variable (g : B.Valid)
include g

theorem one (ht : t ∈ B.range u) : 1 ≤ B.gain t := (g.allow u t ht).1

theorem grant (ht : t ∈ B.range u) : 0 < B.gain t := zero_lt_one.trans_le (g.one ht)

theorem direction (ht : t ∈ B.range u) (mi : i ∈ B.V) (mj : j ∈ B.V) :
    B.gain t * ‖(B.L j).u-(B.L i).u‖ ≤ 2 := by
  have triangle := norm_sub_le_norm_sub_add_norm_sub (B.L j).u B.f.e (B.L i).u
  rw [norm_sub_rev B.f.e] at triangle
  have d : ‖(B.L j).u-(B.L i).u‖ ≤ 2*B.η := by
    linarith only [triangle,g.cap mi,g.cap mj]
  have z := (g.allow u t ht).2.1
  have small := tiny
  unfold tol at small
  linarith only [mul_le_mul_of_nonneg_left d (g.grant ht).le,z,small]

theorem sight (ht : t ∈ B.range u) (mi : i ∈ B.V) (mj : j ∈ B.V) :
    B.gain t * view B.f t ((B.L j).u-(B.L i).u) ≤ t := by
  have pt := g.time ht
  have pg := g.grant ht
  have w (i) (m : i ∈ B.V) :
      B.gain t * |view B.f t (B.L i).u| ≤ 2*accuracy*t := by
    have d := abs_real_inner_le_norm ((B.L i).u-B.f.e) B.f.T
    rw [inner_sub_left,B.f.eT,sub_zero,B.f.normT,mul_one] at d
    have y := mul_le_mul_of_nonneg_right (d.trans (g.cap m)) pg.le
    have a := (g.allow u t ht).2
    linarith only [mul_le_mul_of_nonneg_left (view_abs_le (B.L i).u B.f pt.le) pg.le,
      mul_le_mul_of_nonneg_left (y.trans a.1) pt.le,a.2 m]
  rw [view_sub]
  have v := le_abs_self (view B.f t (B.L j).u)
  have z := neg_le_abs (view B.f t (B.L i).u)
  have small : 4*accuracy ≤ 1 := by have a := tiny; unfold tol at a; linarith
  linarith only [w i mi,w j mj,mul_le_mul_of_nonneg_left v pg.le,
    mul_le_mul_of_nonneg_left z pg.le,mul_le_mul_of_nonneg_right small pt.le]

end Book.Valid

end
end Voronoi.Departure
