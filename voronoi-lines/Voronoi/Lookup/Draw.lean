import Voronoi.Lookup.Directions

/-!
# Maximal selections in all the rows
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset ι} {A : β → Finset ι}

variable (o : Order f d)

variable [Fintype β]

theorem ticket_cost (A : β → Finset ι) : weight (tickets o A) ≤ 2 * weight A := by
  rw [weight,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Bool, ∑ e, (A e).card := sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [weight]

variable [Fintype α]

theorem draw (p : f.Priced L) : Contract (tail f) (demand o) (Fintype.card β) (2 * L) := by
  intro P
  choose A sub x y c using fun e => Rounding.maximal (o.slot (f.port e).1)
    (o.slot (f.port e).2) (requests f e) (P (f.port e).1) (P (f.port e).2)
  have s := select (P:=P) o sub (by intro e a; cases a; exact x e; exact y e)
  have r := p _ _ _ s
  rw [o.weight_marks] at r
  refine ⟨∅,tickets o A,service o c,light o sub,?_⟩
  rw [card_empty,zero_add,mul_assoc]
  exact (ticket_cost o A).trans (Nat.mul_le_mul_left 2 r)

def fee (L : ℕ) := rate (2*L)

abbrev Result (o : Order f d) (L : ℕ) :=
  Access (tail f) (demand o) (Fintype.card β) (fee L)

theorem offer [Nonempty ι] (p : f.Priced L) : Nonempty (Result o L) := by
  haveI : Nonempty β := Nonempty.map f.row ‹Nonempty ι›
  exact (draw o p).access Fintype.card_pos

end
end Voronoi.Lookup
