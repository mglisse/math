import Voronoi.LastLeaf.Charge

/-!
# One entry per row and per key
-/

namespace Voronoi.LastLeaf

open Finset Timeline Endpoint Joint Menu Tickets Lookup Deadline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {y : ι → ℕ} {far : α → Bool}
variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date y)} {A : β → Finset ι}

variable [Nonempty ι] [Fintype α] [Fintype β]

theorem budget (s : Escape f last) (g : Split f far) (o : Layout f y)
    (p : f.Priced L) (m : Fintype.card β + (univ.image last).card ≤ M) :
    Budget (shell f y) id L M := by
  intro A P h
  choose bit b using near s h o
  rw [← together A bit]
  refine (Nat.add_le_add (charge g h o p b false) (charge g h o p b true)).trans ?_
  unfold bill
  have k := Nat.mul_le_mul_left L m
  nlinarith

end
end Voronoi.LastLeaf
