import Voronoi.Menu.Budget

/-!
# One distribution for storage and all loads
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

variable [Fintype α]

variable [Fintype κ]

def budget (D : ℕ) := 4*D+2

structure Mix (v : β → α) (ask : Atom κ β ι → Atom κ β ι → Prop) (C D : ℕ) where
  q : Plans v ask → ℝ
  prob : q ∈ stdSimplex ℝ (Plans v ask)
  stored : ∑ J, q J * J.total ≤ C
  crowd : ∀ x t, ∑ J, q J * J.load x t ≤ D

theorem Contract.mix (h : Contract v ask M D) (pn : 0 < M) :
    Nonempty (Mix v ask (budget D * M) (budget D)) := by
  obtain ⟨q,m,w⟩ := Balance.minimax (Plans.entry (v:=v) (ask:=ask) M)
    ((4*D+2) * (M:ℝ)) (fun _ p => weighted h p)
  refine ⟨q,m,?_,?_⟩
  · simpa only [Plans.entry,budget,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using w none
  · intro x t
    have e := w (some (x,t))
    change (∑ J, q J * ((M : ℝ) * J.load x t)) ≤ _ at e
    simp only [mul_left_comm (q _) (M:ℝ),← mul_sum] at e
    rw [mul_comm _ (M:ℝ)] at e
    have l := le_of_mul_le_mul_left e (by positivity)
    simpa only [budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using l

namespace Mix

variable (f : Mix v ask C D)

def support (a : Atom κ β ι) := ∑ J, f.q J * J.score a
def live (e : β) (i : ι) := f.support (.inr (e,i))
def start (e : β) (i : ι) := ∑ J, f.q J * J.starts e i
def allot (e : β) := ∑ J, f.q J * (J.tickets e).card

theorem pos (J) : 0 ≤ f.q J := f.prob.1 _

theorem nonneg (a) : 0 ≤ f.support a :=
  sum_nonneg fun J _ => mul_nonneg (f.pos _) (J.nonneg a)

theorem serves {a b} (h : ask a b) : 1 ≤ f.support a + f.support b := by
  rw [support,support,← sum_add_distrib,← f.prob.2]
  refine sum_le_sum fun J _ => ?_
  rw [← mul_add]
  exact le_mul_of_one_le_right (f.pos _) (J.answers h)

end Mix

end
end Voronoi.Menu
