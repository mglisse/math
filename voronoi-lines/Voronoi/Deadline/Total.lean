import Voronoi.Deadline.Tables

/-!
# Rule B for two long pairs with a common deadline
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {F : Bool → Family u α β}

def price (L D : ℕ) := (1+L+L)*D + 2*L*L
def cost (L D : ℕ) := price (rate (16*L)) D

open Agreement

theorem cost_bound {l d : ℕ → ℕ} (p : Bound r l) (q : Bound r d) :
    Bound r (fun h => cost (l h) (d h)) := by
  have x : Bound r (fun h => rate (16*l h)) :=
    (Bound.const 4).mul (((Bound.const 4).mul ((Bound.const 16).mul p)).add (Bound.const 2))
  exact ((((Bound.const 1).add x).add x).mul q).add (((Bound.const 2).mul x).mul x)

variable [Fintype ι] [LinearOrder ι]

theorem combine (z : Tables F color M L) (g : Common F last color)
    (r : Recover F) (h : ByColor F color M D) :
    Fintype.card ι ≤ price L D * M := by
  let I := univ.filter (Both z)
  let J := univ.filter fun i => ¬Both z i
  have y : I.card + J.card = Fintype.card ι :=
    (card_filter_add_card_filter_not (s:=univ) (Both z)).trans card_univ
  have a : I.card ≤ _ := paid z h fun i hi => (mem_filter.mp hi).2
  have b : J.card ≤ _ := read z g r fun i hi => (mem_filter.mp hi).2
  rw [← y]
  exact (Nat.add_le_add a b).trans_eq (by unfold price; ring)

variable [Fintype α] [Fintype β] [Fintype κ] [Nonempty ι]

theorem Common.count (g : Common F last color) (r : Recover F) (h : ByColor F color M D)
    (p : ∀ a, (F a).Priced L) (m : Fintype.card β + (univ.image last).card ≤ M) :
    Fintype.card ι ≤ Deadline.cost L D * M := by
  obtain ⟨z⟩ := g.tables (fun a _ _ s => disjoint (g.schedule a) s (p a) m)
    ((Nat.le_add_right ..).trans m)
  exact combine z g r h

/-- Count by rows plus keys. The number of prior marks sharing
a key, and the number of overlaps of a given color, are unrestricted. -/
theorem ruleB (g : Common F last color) (recov : Recover F) (loc : ByColor F color M D)
    (m : Fintype.card β + (univ.image last).card ≤ M)
    (vert : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    (rows : Fintype.card β ≤ 2^h) (test : ∀ a, (F a).Test b Joint.copies C) (r : ℕ) :
    Fintype.card ι ≤ cost (Joint.price b r h C) D * M :=
  g.count recov loc (fun a => (test a).priced vert rows card r) m

end
end Voronoi.Deadline
