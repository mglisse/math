import Voronoi.Lookup.Requests

/-!
# A ticket in either of the two orders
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

def tail (f : Family u α β) (z : Bool × β) := side z.1 (f.port z.2)

def slot (a : Bool) (i : ι) := o.slot (vertex f a i) i

def direction (a : Bool) (i : ι) : Atom Empty (Bool × β) ι :=
  .inr ((a,f.row i),slot o a i)

def demand (x y : Atom Empty (Bool × β) ι) :=
  ∃ i, pick f i = i ∧ x = direction o false i ∧ y = direction o true i

def tickets (A : β → Finset ι) (z : Bool × β) :=
  (A z.2).image (o.slot (tail f z))

theorem ticket (z : Bool × β) (m : i ∈ A z.2) : o.slot (tail f z) i ∈ tickets o A z :=
  mem_image_of_mem _ m

theorem service (c : ∀ e, ∀ i ∈ requests f e, ∃ j ∈ A e,
    o.slot (f.port e).1 i ∈ Rounding.window (P (f.port e).1) (o.slot (f.port e).1 j) ∨
    o.slot (f.port e).2 i ∈ Rounding.window (P (f.port e).2) (o.slot (f.port e).2 j)) :
    Suitable (tail f) (demand o) ∅ (tickets o A) P := by
  rintro _ _ ⟨i,m,rfl,rfl⟩
  obtain ⟨j,n,w|w⟩ := c (f.row i) i (mem_requests.mpr ⟨rfl,m⟩)
  · exact .inl ⟨_,ticket o (false,f.row i) n,w⟩
  · exact .inr ⟨_,ticket o (true,f.row i) n,w⟩

theorem light [Fintype β] (sub : ∀ e, A e ⊆ requests f e) :
    Light (tail f) (tickets o A) P := by
  intro x t _
  have g (z : Bool × β)
      (m : z ∈ (rows (tail f) x).filter fun z => t ∈ tickets o A z) :
      z.2 = f.row ((o.slot x).symm t) := by
    obtain ⟨w,n⟩ := mem_filter.mp m
    obtain ⟨i,l,rfl⟩ := mem_image.mp n
    rw [mem_rows.mp w,Equiv.symm_apply_apply]
    exact (mem_requests.mp (sub z.2 l)).1.symm
  apply le_trans _ (show (univ : Finset Bool).card ≤ 2 by simp)
  exact card_le_card_of_injOn (fun z : Bool × β => z.1) (fun z _ => mem_univ z.1)
    (fun z hz y hy p => Prod.ext p ((g z hz).trans (g y hy).symm))

end
end Voronoi.Lookup
