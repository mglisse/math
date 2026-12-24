import Voronoi.Ticks.Index

/-!
# Choosing a coarse level within the allowed band
-/

namespace Voronoi.Ticks

open Finset
open scoped Classical
noncomputable section

variable {x y z a b : ℝ} {i j k l u v q : ℤ} {m n h : ℕ}
variable {o w C D e r G : ℤ} {B : ℕ}

def multiplier (n : ℕ) (D o : ℤ) := 2*((D-o+297*unit n)/(6*unit n))+3

def level (n : ℕ) (D o : ℤ) := o + 3*unit n*multiplier n D o

theorem limits (n : ℕ) (D o : ℤ) :
    D + 300*unit n < level n D o ∧ level n D o ≤ D + 306*unit n := by
  have p := unit_pos n
  let L := D-o+297*unit n
  let M := 6*unit n
  have g : 0 < M := by unfold M; omega
  have a := Int.emod_add_mul_ediv L M
  have b := Int.emod_nonneg L g.ne'
  have c := Int.emod_lt_of_pos L g
  have e : level n D o = o + M*(L/M) + 9*unit n := by
    change o + 3*unit n*(2*(L/M)+3) = _
    unfold M
    ring
  rw [e]
  unfold M L at *
  omega

theorem spacing (p : Index q n) (D o : ℤ) :
    q < 17179869184*(level n D o-D) ∧ 16777216*(level n D o-D) < q := by
  have z := limits n D o
  have l := p.low
  have h := p.high
  have := unit_pos n
  omega

theorem bigger (p : Index q n) (a : Index r m) (t : n+100 ≤ m) :
    10^25*q < r := by
  have b := unit_big t
  have h := p.high
  have l := a.low
  have := unit_pos n
  norm_num at b ⊢
  omega

theorem other (t : n + 100 ≤ m) (D o : ℤ) :
    period*(3*unit n) ∣ level m D o - o := by
  obtain ⟨k,b⟩ := part t
  refine ⟨k*multiplier m D o,?_⟩
  rw [level,add_sub_cancel_left,b]
  ring

theorem lower_scale (z : Clear n D o) (t : n + 100 ≤ m) (e : level m i o ≤ level n D o) :
    level m i o < D-32 := by
  have a := z _ (other t i o)
  have := (limits n D o).2
  have := unit_pos n
  omega

theorem unequal (z : Clear n D o) (t : n + 100 ≤ m) : level m i o ≠ level n D o := by
  intro l
  have a := lower_scale z t l.le
  have := (limits n D o).1
  have := unit_pos n
  omega

theorem grid_gap (t : n ≤ m) (a : level n D o < level m i o) :
    3*unit n ≤ level m i o - level n D o := by
  apply Int.le_of_dvd (sub_pos.mpr a)
  have l : 3*unit n ∣ 3*unit m := mul_dvd_mul_left _ (unit_dvd t)
  rw [level,level,add_sub_add_left_eq_sub]
  exact dvd_sub (dvd_mul_of_dvd_left l _) (dvd_mul_right ..)

theorem direct (y : multiplier n D o % period = multiplier n i o % period)
    (a : level n D o < level n i o) :
    period*(3*unit n) ≤ level n i o - level n D o := by
  apply Int.le_of_dvd (sub_pos.mpr a)
  have h : period ∣ multiplier n i o - multiplier n D o := by
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,y,sub_self,Int.zero_emod]
  rw [level,level,add_sub_add_left_eq_sub,←mul_sub,mul_comm period]
  exact mul_dvd_mul_left _ h

end
end Voronoi.Ticks
