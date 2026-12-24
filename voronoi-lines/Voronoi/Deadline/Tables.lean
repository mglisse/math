import Voronoi.Deadline.Color

/-!
# One stored direction finds the other at its own start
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

def Recover (F : Bool → Family u α β) := ∀ a i j, (F a).row i = (F a).row j →
  (F (!a)).row i = (F (!a)).row j → i = j

variable [Fintype ι] [LinearOrder ι]
variable {I : Finset ι}

theorem read (z : Tables F color M L) (g : Common F last color) (r : Recover F)
    (miss : ∀ i ∈ I, ¬Both z i) : I.card ≤ L*M*L + L*M*L := by
  let key (a : Bool) i := (row F a i,z.tick (row F a i) (day u i))
  have mem (a) (i) (m : i ∈ I) : key a i ∈ z.stock := z.listed (ready z i (miss i m) a)
  choose first n s using fun a => representatives I z.stock (key a) u (mem a) z.paid
  have eq (a) (i) (m : i ∈ I) : row F a (first a i) = row F a i :=
    congrArg Prod.fst (s a i m).2.1
  let B a := I.filter fun i => u (first (!a) i) ≤ u (first a i)
  have size (a) : (B a).card ≤ L*M*L := by
    refine decode (first a) (row F (!a))
      (fun j => z.out (pole F (row F a j)) (day u j)) (fun _ => z.degree _ _)
      ((card_le_card (image_mono _ (filter_subset _ _))).trans (n a)) ?_ ?_
    · intro i h
      obtain ⟨m,l⟩ := mem_filter.mp h
      have q : z.tick (row F (!a) (first (!a) i)) (day u (first (!a) i)) =
          z.tick (row F (!a) i) (day u i) := congrArg Prod.snd (s (!a) i m).2.1
      rw [eq _ _ m] at q
      have y : pole F (row F a i) = pole F (row F (!a) i) := g.equal _ _ _
      dsimp only
      rw [eq a i m,y]
      exact z.between (ready z i (miss _ m) (!a)) (day_le.mpr l)
        (day_le.mpr (s a i m).2.2) q
    · intro i hi j hj e l
      have w : row F a i = row F a j := (eq a i (mem_filter.mp hi).1).symm.trans
        ((congrArg (row F a) e).trans (eq a j (mem_filter.mp hj).1))
      exact r a i j (congrArg Prod.snd w) (congrArg Prod.snd l)
  have sub : I ⊆ B false ∪ B true := by
    intro i hi
    rcases le_total (u (first true i)) (u (first false i)) with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,l⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,l⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (size _) (size _)))

end
end Voronoi.Deadline
