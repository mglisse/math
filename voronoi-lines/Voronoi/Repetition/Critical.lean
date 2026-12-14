import Voronoi.Repetition.Capacity

/-!
# Counting splits where both sides continue
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {V : Finset ι}

theorem credit_tree (p : v.length+n ≤ h) (x : Separated S U) (s : U ⊆ T)
    (y : Separated S V) (t : V ⊆ T) (b : ℕ) :
    tally n v (Fork T S 2) ≤ credit T S U V b h v +
      (2*maximum b h+1)*tally n v (Paid T S U V b h) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have u := ih (v:=false :: v) (by simp; omega)
    have w := ih (v:=true :: v) (by simp; omega)
    have z := credit_step (show v.length < h by omega) x s y t b
    rw [tally_add,tally_add (R:=Paid T S U V b h),mul_add,mul_add]
    omega

def branchCost (b h : ℕ) := (2*maximum b h+1) * 2^b * (2*listCost b h)

/-- Sum over all the choices of an edge. In particular the left side
can count many descendants of a single edge at the same depth. -/
theorem critical_total (lim : Limit E A b D) (q : 0 < b) (p : Valid P T)
    (c : Charged E A P) (h : ℕ) :
    ∑ e ∈ E, tally h [] (Fork T (A e) 2) ≤ maximum b h * E.card +
      branchCost b h * D * weight P := by
  let R := fun e : α × α => Paid T (A e) (P e.1) (P e.2) b h
  calc
    _ ≤ ∑ e ∈ E, (maximum b h + (2*maximum b h+1)*tally h [] (R e)) := by
      refine sum_le_sum fun e m => ?_
      obtain ⟨x,y⟩ := c e m
      exact (credit_tree (v:=[]) (n:=h) (h:=h) (by simp) x (p _) y (p _) b).trans
        (Nat.add_le_add_right (credit_bound ..) _)
    _ = maximum b h * E.card + (2*maximum b h+1) * ∑ e ∈ E, tally h [] (R e) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm E.card,← mul_sum]
    _ ≤ _ := Nat.add_le_add_left
      ((Nat.mul_le_mul_left _ (paid_total lim q p h)).trans_eq (by unfold branchCost; ring)) _

end
end Voronoi.Repetition
