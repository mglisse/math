import Voronoi.Ticks.Order

/-!
# Tracking the rounding cost of products and quotients
-/

namespace Voronoi.Ticks

open Finset
open scoped Classical
noncomputable section

variable {x y z a b : ℝ} {i j k l u v q : ℤ} {m n h : ℕ}

theorem mul (p : 0 < x) (q : 0 < y) :
    tick x + tick y ≤ tick (x*y) ∧ tick (x*y) ≤ tick x + tick y + 1 := by
  constructor
  · exact high ((add ..).trans_le (mul_le_mul (lower p) (lower q) (pos _).le p.le))
  have b := mul_lt_mul_of_pos_left (upper y) p
  have c := b.trans (mul_lt_mul_of_pos_right (upper x) (pos _))
  rw [←add] at c
  have := low c (mul_pos p q)
  omega

theorem div (p : 0 < x) (q : 0 < y) :
    tick x - tick y - 1 ≤ tick (x/y) ∧ tick (x/y) ≤ tick x - tick y := by
  have u := mul (div_pos p q) q
  rw [div_mul_cancel₀ _ q.ne'] at u
  omega

theorem inv (p : 0 < x) : -tick x - 1 ≤ tick x⁻¹ ∧ tick x⁻¹ ≤ -tick x := by
  simpa only [one_div,tick_one,zero_sub] using div one_pos p

theorem pow (p : 0 < x) (n : ℕ) :
    n*tick x ≤ tick (x^n) ∧ tick (x^n) ≤ n*(tick x+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    have := mul (pow_pos p n) p
    omega

theorem sum (p : 0 < x) (q : 0 < y) :
    max (tick x) (tick y) ≤ tick (x+y) ∧ tick (x+y) ≤ max (tick x) (tick y)+1 := by
  have a : x < pow16 (max (tick x) (tick y)+1) := below (by omega)
  have b : y < pow16 (max (tick x) (tick y)+1) := below (by omega)
  have d : x+y < pow16 (max (tick x) (tick y)+1+1) := by
    rw [succ]
    linarith
  have t := low d (add_pos p q)
  exact ⟨max_le (mono p (le_add_of_nonneg_right q.le)) (mono q (le_add_of_nonneg_left p.le)),
    by omega⟩

theorem gap (p : 0 < x) (q : 0 < y) (u : i+tick x < tick y) : pow16 i*x < y :=
  less q (by rw [shift _ p]; exact u)

theorem jump (p : 0 < x) (q : 0 < y) (a : z ≤ pow16 i) (h : i+tick x < tick y) :
    z*x < y :=
  (mul_le_mul_of_nonneg_right a p.le).trans_lt (gap p q h)

theorem between (p : 0 < x) (q : 0 < y) (a : y ≤ pow16 i*x) : tick y ≤ i+tick x :=
  (mono q a).trans_eq (shift i p)

theorem same (p : 0 < x) (b : tick x = tick y) : y ≤ 16*x := by
  have v := upper y
  rw [← b,succ] at v
  exact v.le.trans (mul_le_mul_of_nonneg_left (lower p) (by norm_num))

end
end Voronoi.Ticks
