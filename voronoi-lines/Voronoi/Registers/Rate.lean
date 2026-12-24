import Voronoi.Registers.Charge

/-!
# A density test on the names used by the original pairs
-/

namespace Voronoi.Registers

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {α β ι : Type} {z : α → α → β} {H F : Finset (Tag α ι × Tag α ι)}
variable {E : Finset (α × α)} {L C D h b m n q k d : ℕ}

open Log.Cut.Overlap

/-- Count a pair once regardless of how many reference events it has. -/
def Rate (z : α → α → β) (E : Finset (α × α)) (C : ℕ) :=
  Thin (name z false) (name z true) E C

theorem Rate.grow (r : Rate z E C) (h : C ≤ D) : Rate z E D :=
  (show E.card ≤ _ from r).trans (Nat.mul_le_mul_right _ h)

theorem Rate.empty (z : α → α → β) (C : ℕ) : Rate z ∅ C := by
  unfold Rate Thin
  simp

theorem from_cheap [Fintype α] (c : Cheap E C) (z : α → α → β) : Rate z E C := by
  let V := (E.image (name z false)).image Prod.fst ∪ (E.image (name z true)).image Prod.fst
  let p := fun x => if x ∈ V then 1 else 0
  have t : ∑ x, p x = V.card := by simp [p]
  have s (e) (m : e ∈ E) : min (p e.1) (p e.2) = 1 := by
    have a (k : Bool) : side k e ∈ (E.image (name z k)).image Prod.fst :=
      mem_image.mpr ⟨_,mem_image_of_mem (name z k) m,rfl⟩
    have l : e.1 ∈ V := mem_union_left _ (a false)
    have r : e.2 ∈ V := mem_union_right _ (a true)
    simp [p,l,r]
  have b := c p
  rw [sum_congr rfl s,sum_const,smul_eq_mul,mul_one,t] at b
  have v : V.card ≤ (E.image (name z false)).card + (E.image (name z true)).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine b.trans (Nat.mul_le_mul_left _ ?_)
  unfold Log.Cut.Overlap.mass
  convert v using 1
  congr! 3

variable [LinearOrder ι] {A : α × α → Finset ι}

theorem restrict {G : Finset (α × α)} (u : Many E A m) (s : G ⊆ E) : Many G A m := by
  obtain ⟨f,g,w⟩ := u
  let i : G → E := fun e => ⟨e.val,s e.property⟩
  exact ⟨fun k e => f k (i e),fun k e => g k (i e),fun _ _ h e d => w _ _ h (i e) (i d)⟩

theorem test {κ : Type} [LinearOrder κ] {B : α × α → Finset κ}
    [Fintype α] [Fintype ι] (c : Copies H L) (agree : Fixed H z)
    (r : ∀ E, Many E B m → Rate z E C)
    (y : Many (H.image labels) B m) : Cheap H (L*(2*(2*C))) :=
  paid c agree (peel fun _ s => r _ (restrict y s))

end
end Voronoi.Registers
