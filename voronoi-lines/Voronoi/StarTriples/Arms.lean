import Voronoi.StarTriples.Triples

/-!
# Ordered layers and distinct label pairs on the selected path
-/

namespace Voronoi.StarTriples

open Finset Endpoint Log Log.Cut Log.Cut.Overlap Compression
open scoped Classical
noncomputable section

variable {Z α β ι : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b : ℕ} {a : Bool} {e x y z : Z} {j : β}
variable {P Q : ι → Z → Z → Prop} {U W : Finset ι}

def tri (e x z : Z) : Finset Z := {e,x,z}

theorem mem {u : Z} : u ∈ tri e x z ↔ u = e ∨ u = x ∨ u = z := by simp [tri]

theorem Path.sub (p : Path V l E e x z) : tri e x z ⊆ E := by
  intro u m
  rcases mem.mp m with rfl|rfl|rfl
  · exact p.center
  · exact p.first
  exact p.last

theorem Path.touches (p : Path V l E e x z) {w} (m : w ∈ tri e x z) :
    ∃ a, V a e = V a w := by
  rcases mem.mp m with rfl|rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,p.right⟩
  exact ⟨false,p.left⟩

theorem Path.injective (h : Path V l E e x z) (g : Bounded V l E L) :
    Set.InjOn l (tri e x z : Set Z) := by
  obtain ⟨_,u,f,_⟩ := h.labels g
  have diff : l x ≠ l z := fun a => f ((congrArg Prod.fst a).trans u)
  intro w m v n a
  change w ∈ tri e x z at m
  change v ∈ tri e x z at n
  rcases mem.mp m with rfl|rfl|rfl <;> rcases mem.mp n with rfl|rfl|rfl <;>
    first | rfl | exact (h.start a).elim | exact (h.finish a).elim | exact (diff a).elim |
      exact (h.start a.symm).elim | exact (h.finish a.symm).elim | exact (diff a.symm).elim

theorem ordered {P Q : Fin n → Z → Z → Prop} (g : Bounded V l E L) (p : Total P) (q : Total Q)
    (many : 4*b ≤ n)
    (test : ∀ ⦃e x z⦄, Path V l E e x z → ∀ t : Fin b ↪o Fin n,
      (∀ i, P (t i) e x ∧ Q (t i) e z) → False) :
    ThinAt V E (cost n L) := by
  have sz : (univ : Finset (Fin n)).card = n := by simp
  refine (graph g p q (W:=univ) (many.trans_eq sz.symm) ?_).trans_eq ?_
  · intro e x z path U _ h u
    obtain ⟨T,sub,eq⟩ := le_card_iff_exists_subset_card.mp h
    exact test path (T.orderEmbOfFin eq) fun i => u _ (sub (orderEmbOfFin_mem T eq i))
  rw [sz]

end
end Voronoi.StarTriples
