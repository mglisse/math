import Voronoi.Overlap.Peel
import Voronoi.ContactOrder.Weights

/-!
# Charging a repeated graph after remembering one additional name at each endpoint
-/

namespace Voronoi.Registers

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {α β ι : Type} {z : α → α → β} {H F : Finset (Tag α ι × Tag α ι)}
variable {E : Finset (α × α)} {L C D h b m n q k d : ℕ}

open Log.Cut.Overlap

def name (z : α → α → β) (a : Bool) (e : α × α) :=
  (side a e,z (side a e) (side (!a) e))

/-- The extra name can depend on the pair, but agrees at every vertex of
the test, which also has a reference event. -/
def Fixed (H : Finset (Tag α ι × Tag α ι)) (z : α → α → β) :=
  ∃ g : Tag α ι → α × β, ∀ e ∈ H, ∀ a, g (side a e) = name z a (labels e)

variable [LinearOrder ι]

theorem one {g : Tag α ι → α × β} (c : Copies H L) (a : Bool)
    (B : α × β → Finset (α × α)) (small : ∀ t, (B t).card ≤ C)
    (fits : ∀ e ∈ F, g (side a e) = name z a (labels e))
    (sub : F ⊆ H) (uses : ∀ e ∈ F, labels e ∈ B (name z a (labels e))) (t : Tag α ι) :
    (F.filter fun e => side a e = t).card ≤ C*L := by
  let f := fun u => H.filter fun e => side a e = t ∧ labels e = u
  have inside : (F.filter fun e => side a e = t) ⊆ (B (g t)).biUnion f := by
    intro e he
    obtain ⟨mem,rfl⟩ := mem_filter.mp he
    refine mem_biUnion.mpr ⟨labels e,?_,mem_filter.mpr ⟨sub mem,rfl,rfl⟩⟩
    rw [fits _ mem]
    exact uses _ mem
  exact (card_le_card inside).trans ((Storage.union_card_le _ f fun _ _ => c a t _).trans
    (Nat.mul_le_mul_right _ (small _)))

variable [Fintype α] [Fintype ι]

theorem paid (c : Copies H L) (agree : Fixed H z)
    (r : Log.Charged (H.image labels) (name z false) (name z true) C) :
    Cheap H (L*(2*C)) := by
  obtain ⟨g,f⟩ := agree
  obtain ⟨X,Y,x,y,h⟩ := r
  let A := H.filter fun e => labels e ∈ X (name z false (labels e))
  let B := H.filter fun e => labels e ∈ Y (name z true (labels e))
  have sub : H ⊆ A ∪ B := by
    intro e w
    rcases h _ (mem_image_of_mem _ w) with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨w,l⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨w,l⟩)
  have payA : Cheap A (C*L) := by
    apply one_end false
    intro t
    convert one (F:=A) c false X x (fun e m => f e (mem_filter.mp m).1 false) (filter_subset _ _)
      (fun _ m => (mem_filter.mp m).2) t using 2
    ext e
    simp only [mem_filter]
  have payB : Cheap B (C*L) := by
    apply one_end true
    intro t
    convert one (F:=B) c true Y y (fun e m => f e (mem_filter.mp m).1 true) (filter_subset _ _)
      (fun _ m => (mem_filter.mp m).2) t using 2
    ext e
    simp only [mem_filter]
  intro p
  apply (sum_le_sum_of_subset sub).trans
  rw [show L*(2*C) = C*L+C*L by ring,add_mul]
  apply le_trans _ (Nat.add_le_add (payA p) (payB p))
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

end
end Voronoi.Registers
