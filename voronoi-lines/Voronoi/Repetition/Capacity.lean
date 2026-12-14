import Voronoi.Repetition.Branch

/-!
# A polynomial bound on the number of unpaid branches
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {M l' r' l₁ l₂ r₁ r₂ : ℕ} {V : Finset ι}

/-- A tree of height at most l, with one continuing child required to
lose one unit of r at each fork. M is a common bound for l. -/
def capacity (M l r : ℕ) := (l+1)*(M+2)^r

theorem capacity_mono (M : ℕ) (u : l ≤ l') (v : r ≤ r') :
    capacity M l r ≤ capacity M l' r' :=
  Nat.mul_le_mul (Nat.add_le_add_right u _) (Nat.pow_le_pow_right (by omega) v)

theorem capacity_two (m : l ≤ M) (a : l₁ < l) (c : l₂ < l)
    (x : r₁ ≤ r) (y : r₂ < r) :
    1 + (capacity M l₁ r₁ + capacity M l₂ r₂) ≤ capacity M l r := by
  have p := capacity_mono M (show l₁ ≤ l-1 by omega) x
  have q := capacity_mono M (show l₂ ≤ M by omega) (show r₂ ≤ r-1 by omega)
  refine (Nat.add_le_add_left (Nat.add_le_add p q) 1).trans ?_
  have t : 0 < (M+2)^(r-1) := by positivity
  have e : (M+2)^r = (M+2)^(r-1)*(M+2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  simp only [capacity,e,show l-1+1=l by omega]
  nlinarith only [t]

def maximum (b h : ℕ) := capacity (cap b h) (cap b h) (5*b)

def credit (T S U V : Finset ι) (b h : ℕ) (v : List Bool) :=
  if 2 ≤ pop T S v then capacity (cap b h) (room T S b h v) (left T S U V b h v) else 0

theorem credit_bound (T S U V : Finset ι) (b h : ℕ) (v : List Bool) :
    credit T S U V b h v ≤ maximum b h := by
  rw [credit]
  split
  · exact capacity_mono _ (Nat.sub_le ..) (Nat.sub_le ..)
  · exact Nat.zero_le _

theorem credit_mono (T S U V : Finset ι) (b h : ℕ) (v : List Bool) (a : Bool) :
    credit T S U V b h (a :: v) ≤ credit T S U V b h v := by
  rw [credit,credit]
  split
  · next g =>
    rw [if_pos (g.trans (pop_mono T S (List.suffix_cons ..)))]
    exact capacity_mono _ (room_mono ..) (left_mono ..)
  · exact Nat.zero_le _

theorem credit_unpaid (p : v.length < h) (g : Fork T S 2 v)
    (x : Fork T U 1 v) (y : Fork T V 1 v) (u : ¬Paid T S U V b h v) :
    1 + (credit T S U V b h (false :: v) + credit T S U V b h (true :: v)) ≤
      credit T S U V b h v := by
  obtain ⟨l,a,r⟩ := branch p g x y u
  have c := g.size
  rw [credit,credit,credit,if_pos (g false),if_pos (g true),if_pos (by omega : 2 ≤ pop T S v)]
  have m : room T S b h v ≤ cap b h := Nat.sub_le ..
  cases a
  · rw [add_comm (capacity ..)]
    exact capacity_two m (l true) (l false) (left_mono ..) r
  · exact capacity_two m (l false) (l true) (left_mono ..) r

theorem credit_one (g : ¬Fork T S 2 v) (U V : Finset ι) (b h : ℕ) :
    credit T S U V b h (false :: v) + credit T S U V b h (true :: v) ≤
      credit T S U V b h v := by
  rw [fork_iff,not_and_or] at g
  rcases g with p | p
  · rw [credit,if_neg p,zero_add]
    exact credit_mono ..
  · rw [add_comm,credit,if_neg p,zero_add]
    exact credit_mono ..

theorem credit_step (p : v.length < h)
    (x : Separated S U) (s : U ⊆ T) (y : Separated S V) (t : V ⊆ T) (b : ℕ) :
    (if Fork T S 2 v then 1 else 0) +
      (credit T S U V b h (false :: v) + credit T S U V b h (true :: v)) ≤
    credit T S U V b h v + (2*maximum b h+1) * (if Paid T S U V b h v then 1 else 0) := by
  split_ifs with g a a
  · rw [mul_one]
    have m := credit_bound T S U V b h (false :: v)
    have n := credit_bound T S U V b h (true :: v)
    omega
  · rw [mul_zero,add_zero]
    exact credit_unpaid p g (g.events x s) (g.events y t) a
  · exact (g a.1).elim
  · rw [zero_add,mul_zero,add_zero]
    exact credit_one g U V b h

end
end Voronoi.Repetition
