import Voronoi.Spans.Ends

/-!
# A mark either contains a stored endpoint or has a neighbor throughout
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable (f : Flow B C D)

/-- A directed interval available at every time from its own start
through the right endpoint of the mark. -/
def arcs (a : ι → ι) (i : ι) (S : Finset α) :=
  f.copies.filter fun d => d.2.1 ∈ S ∧ d.2.2 ∈ S ∧ d.2.1 ≠ d.2.2 ∧
    d.1 ≤ a i ∧ ∀ u, d.1 ≤ u → u ≤ i → d.2.2 ∈ f.out u d.2.1

theorem whole (l : 1 ≤ 2 * f.live x y t) (p : a i ≤ t) (q : t ≤ i)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (m : ¬Meets a (ends f x y) i) :
    (f.first x y t,x,y) ∈ arcs f a i S := by
  have aslot : f.first x y t ∈ f.slots x y :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,l⟩)
  have lower : f.first x y t ≤ a i := le_of_not_gt fun h =>
    m ⟨_,mem_union_left _ aslot,h.le,(f.first_le _ _ _).trans q⟩
  have upper : i ≤ last f x y (f.first x y t) := le_of_not_gt fun h =>
    m ⟨_,mem_union_right _ (mem_image_of_mem _ aslot),p.trans (le_last f l),h.le⟩
  exact mem_filter.mpr ⟨is_copy f aslot,hx,hy,ne,lower,
    fun _ hu hi => active f l hu (hi.trans upper)⟩

theorem without_arcs (v : Visits g a B) (s : S ⊆ g i)
    (h : ¬(arcs f a i S).Nonempty) (m : e ∈ two S) : Meets a (points f e) i := by
  obtain ⟨x,y,z⟩ := mem_two.mp m
  obtain ⟨t,mt,p,q⟩ := v.hit (e:=e) (mem_two.mpr ⟨s x,s y,z⟩)
  have b : 1 ≤ f.live e.1 e.2 t + f.live e.2 e.1 t := f.enough _ _ _ mt
  by_contra no
  by_cases l : 1 ≤ 2 * f.live e.1 e.2 t
  · apply h
    refine ⟨_,whole f l p q x y z.ne ?_⟩
    rintro ⟨u,mu,j⟩
    exact no ⟨u,mem_union_left _ mu,j⟩
  apply h
  have r : 1 ≤ 2 * f.live e.2 e.1 t := by linarith only [b,l]
  refine ⟨_,whole f r p q y x z.ne' ?_⟩
  rintro ⟨u,mu,j⟩
  exact no ⟨u,mem_union_right _ mu,j⟩

end
end Voronoi.Spans
