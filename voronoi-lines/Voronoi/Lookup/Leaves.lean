import Voronoi.Lookup.Lists

/-!
# What can be recovered from a record on another row
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable [Fintype ι] [Fintype β] [LinearOrder ι]

structure View (f : Family u α β) (L : ℕ) where
  start : ι → ι
  dir : ι → Bool
  out : α → ι → Finset β
  paid : (univ.image start).card ≤ L * Fintype.card β
  size : ∀ v j, (out v j).card ≤ L
  used : ∀ i, f.row (start i) = f.row i
  low : ∀ i, u (start i) ≤ u i
  seen : ∀ i j, let v := vertex f (dir i) i
    u (start i) < u i → u (start i) ≤ u j → f.Linked v j i → f.row i ∈ out v j

theorem Offer.view (z : Offer f d L) : Nonempty (View f (2*fee L)) := by
  refine ⟨z.start,z.dir,(fun v j => z.out v (early f v j) ∪ z.out v (late f v j)),?_,
    ?_,z.used,z.low,?_⟩
  · rw [mul_assoc]
    apply z.paid.trans
    omega
  · intro v j
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (z.size _ _) (z.size _ _))
  · intro i j v span low link
    have e : f.Linked v i (pick f i) :=
      f.together _ (pick_spec f i).1.symm (pick_spec f i).2.ge
    have s := same (z.dir i) (z.used i) (z.low i)
    obtain ⟨w,r,a,b⟩ := touch (longer s e) (longer link e) low
      (span.trans_eq (pick_spec f i).2.symm) d
    have q := z.seen i w a b
    rcases r with rfl|rfl
    · exact mem_union_left _ q
    · exact mem_union_right _ q

theorem view [Fintype α] [Nonempty ι] (p : f.Priced L) : Nonempty (View f (2*fee L)) := by
  obtain ⟨o⟩ := order f fun _ => false
  obtain ⟨z⟩ := offer o p
  obtain ⟨w⟩ := readout z
  exact w.view

end
end Voronoi.Lookup
