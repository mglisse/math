import Voronoi.Exponent.Bipartite
import Voronoi.Exponent.Sparse

/-!
# Splitting edges into stars by a bounded index
-/

namespace Voronoi.Exponent.Count.Sparse

open Finset
open scoped Classical

variable {α β : Type} {q n : ℕ}

variable {V : Finset β} {F : β → β → Prop}
variable {side : β → Prop} [DecidableEq β]

open Layers

theorem single (left : ∀ ⦃x y⦄, F x y → side x ∧ ¬side y)
    (one : ∀ ⦃x y z⦄, F x y → F x z → y = z) : Sparse V F q 1 := by
  have ne : ∀ x, ¬F x x := fun _ h => (left h).2 (left h).1
  apply Sparse.base ne
  have sides : Bipartite (either F) side := by
    rintro x y (f|f)
    · exact iff_of_true (left f).1 (left f).2
    · exact iff_of_false (left f).2 (not_not.mpr (left f).1)
  apply leaf_exclusion (either_simple ne) sides
  intro W _ _ _ a
  obtain ⟨e,he⟩ := a
  have mem {p : β × β} (h : p ∈ pairs (either F) side W) : F p.1 p.2 := by
    obtain ⟨_,f|f,t⟩ := mem_pairs.mp h
    · exact f
    · exact ((left f).2 t).elim
  refine ⟨e,he,.inl ?_⟩
  intro f hf eq
  exact Prod.ext eq (one (mem hf) (eq.symm ▸ mem he))

private noncomputable def index (S : Finset α) (e : α) : ℕ :=
  if h : e ∈ S then (Fintype.equivFin ↥S ⟨e,h⟩).val else 0

private theorem index_inj (S : Finset α) {e f : α} (he : e ∈ S) (hf : f ∈ S)
    (eq : index S e = index S f) : e = f := by
  rw [index,dif_pos he,index,dif_pos hf] at eq
  exact congrArg Subtype.val ((Fintype.equivFin ↥S).injective (Fin.ext eq))

theorem one_end (left : ∀ ⦃x y⦄, F x y → side x ∧ ¬side y)
    (L : β → Finset α) (cap : ∀ x, (L x).card ≤ n) (w : α → β)
    (cover : ∀ ⦃x y⦄, F x y → ∃ e ∈ L x, w e = y) : Sparse V F q n := by
  let G (i : ℕ) (x y : β) := F x y ∧ ∃ e ∈ L x, w e = y ∧ index (L x) e = i
  rw [← Nat.mul_one n]
  refine Sparse.codes (range n) G (card_range _).le ?_ ?_
  · intro x y g
    obtain ⟨e,he,rfl⟩ := cover g
    refine ⟨_,mem_range.mpr ?_,g,e,he,rfl,rfl⟩
    rw [index,dif_pos he]
    exact (Fin.isLt _).trans_le ((Fintype.card_coe _).le.trans (cap _))
  · intro i _
    refine single (side:=side) (fun _ _ g => left g.1) ?_
    rintro x _ _ ⟨_,e,he,rfl,p⟩ ⟨_,f,hf,rfl,r⟩
    exact congrArg w (index_inj _ he hf (p.trans r.symm))

end Voronoi.Exponent.Count.Sparse
