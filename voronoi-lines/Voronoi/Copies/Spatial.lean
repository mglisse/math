import Voronoi.Copies.Order
import Voronoi.Copies.Price
import Voronoi.Short.Order

/-!
# Using the spatial order on sets of copies
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

variable [LinearOrder β] {f : Finset α → Finset β} {H : Finset (Finset β)} {E : Finset (β × β)}
variable {X : Type} [MetricSpace X] {K : ℝ} {w : Finset α → X}
open Short

namespace Names
variable (h : Names M p v f)
include h

omit [Fintype α] in
theorem test {i : Finset β} (A : Annuli b K)
    (t : Price p v (A.record (occurrences M) w (i.image p)) L)
    (E : Finset (β × β))
    (sub : ∀ e ∈ E, A.record (occurrences (M.image f)) (w ∘ image p) i e.1 e.2) : Cheap E L := by
  refine t E ?_
  intro e he
  have one {j} (s : j ∈ occurrences (M.image f) e) :
      j.image p ∈ occurrences M (Prod.map p p e) ∧ v (p e.1) (p e.2) = e.1 ∧
        v (p e.2) (p e.1) = e.2 := by
    obtain ⟨z,l⟩ := mem_occurrences.mp s
    exact ⟨mem_occurrences.mpr ⟨(h.inv z).1,(h.ends z l).1⟩,(h.ends z l).2⟩
  obtain ⟨⟨j,d,c⟩,s⟩ := sub e he
  refine ⟨⟨⟨_,(one d).1,c⟩,?_⟩,(one d).2⟩
  intro u
  obtain ⟨l,y,z⟩ := s u
  exact ⟨_,(one y).1,z⟩

theorem spatial (sm : M.card ≤ 2^q) (pk : 0 < K) (pack : Spatial.Packing X (8*K+2) D)
    (check : ∀ i ∈ M, ∀ A : Annuli b K, Price p v (A.record (occurrences M) w i) L)
    (pos : 1 ≤ n) (leaf : ∀ i ∈ M, Divided (fiber M w i) a n)
    (size : ∀ i ∈ M, i.card = k+2) (cap : k ≤ 2) :
    M.card ≤ (Count.support M).card * (a * fee (n*(price (Space.need D b) q*(L+1)+1))) := by
  let z := w ∘ image p
  obtain ⟨r,inj,l⟩ := Orders.spatial_priced (M:=M.image f) (w:=z) pk pack
    (fun i m A => h.test A (check _ (h.inv m).1 A))
  have s := card_image_le (s:=M) (f:=f) |>.trans sm
  have g : Divided (M.image f) a (n*(price (Space.need D b) q*(L+1)+1)) := by
    refine Divided.stage pos (layer (valid _ _) s l) (occupied (r ∘ z) ?_)
    intro i hi
    have sub : fiber M w (i.image p) ⊆ M := filter_subset _ _
    apply ((h.sub sub).divided (leaf _ (h.inv hi).1)).sub
    intro j hj
    obtain ⟨m,e⟩ := mem_fiber.mp hj
    letI : DecidableEq X := Classical.typeDecidableEq _
    have d := inj (mem_image_of_mem z m) (mem_image_of_mem z hi) e
    exact mem_image.mpr ⟨_,mem_fiber.mpr ⟨(h.inv m).1,d⟩,(h.inv m).2⟩
  have c := g.count (Nat.mul_pos pos (Nat.succ_pos _)) cap (by
    intro i m
    obtain ⟨j,u,rfl⟩ := mem_image.mp m
    exact (h.size j u).trans (size j u))
  rw [← card_image_of_injOn h.inj]
  exact c.trans (Nat.mul_le_mul_right _ h.supported)

end Names

end
end Voronoi.Copies
