import Voronoi.Menu.Charge

/-!
# Ticket multiplicity at a price event
-/

namespace Voronoi.Menu

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α β κ ι : Type} {n m k b r C D M L : ℕ}
variable {v : β → α} {x : α} {e : β} {i j t : ι} {z : κ}

variable [Fintype ι] [LinearOrder ι]
variable {ask : Atom κ β ι → Atom κ β ι → Prop}
variable {P : α → Finset ι} {A : β → Finset ι} {R : Finset κ}

variable [Fintype β]
variable {w : α → ι → ℝ}

def rows (v : β → α) (x : α) := univ.filter fun e => v e = x

theorem mem_rows : e ∈ rows v x ↔ v e = x := mem_filter.trans (and_iff_right (mem_univ _))

def Light (v : β → α) (A : β → Finset ι) (P : α → Finset ι) :=
  ∀ x, ∀ i ∈ P x, ((rows v x).filter fun e => i ∈ A e).card ≤ 2

def Tags (w : α → ι → ℝ) (x : α) := events (w x)

theorem surcharge (pos : ∀ x i, 0 ≤ w x i) (h : Light v A (Tags w)) (x : α) :
    (∑ e ∈ rows v x, ∑ i ∈ A e, if i ∈ events (w x) then w x i else 0) ≤
      2 * ∑ i, w x i := by
  calc
    _ = ∑ i, ∑ e ∈ rows v x with i ∈ A e, if i ∈ events (w x) then w x i else 0 := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      conv_rhs => rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ ≤ ∑ i, 2 * w x i := by
      refine sum_le_sum fun i _ => ?_
      by_cases q : i ∈ events (w x)
      · simp only [if_pos q,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h x i q) (pos x i)
      · simp only [if_neg q,sum_const,smul_zero]
        exact mul_nonneg (by norm_num) (pos x i)
    _ = _ := (mul_sum ..).symm

namespace Plans

variable (J : Plans v ask)

def total := J.records.card + weight J.tickets
def load (x : α) (t : ι) := ∑ e ∈ rows v x, J.live e t

theorem charged (pos : ∀ x i, 0 ≤ w x i) (pr : J.marks = Tags w)
    (h : Light v J.tickets (Tags w)) (x : α) :
    ∑ t, w x t * J.load x t ≤
      (∑ e ∈ rows v x, ((J.tickets e).card : ℝ)) + 2 * ∑ t, w x t := by
  simp only [load,mul_sum]
  rw [sum_comm]
  apply le_trans _ (add_le_add_right ((surcharge pos h x).trans_eq (mul_sum ..)) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have p := J.pay_tickets pos pr e
  rw [mem_rows.mp he] at p
  exact p

end Plans

end
end Voronoi.Menu
