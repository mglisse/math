import Voronoi.LastLeaf.Near

/-!
# Paying for requests in the public order
-/

namespace Voronoi.LastLeaf

open Finset Timeline Endpoint Joint Menu Tickets Lookup Deadline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {y : ι → ℕ} {far : α → Bool}
variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date y)} {A : β → Finset ι}

variable [Nonempty ι] [Fintype α] [Fintype β]

def Split (f : Family u α β) (far : α → Bool) :=
  ∀ e, far (f.port e).1 = false ∧ far (f.port e).2 = true

theorem charge (g : Split f far) (h : Separate (shell f y) id A P) (o : Layout f y)
    (p : f.Priced L) {bit : β → ι → Bool}
    (b : ∀ e i, Works f last A e i (bit e i) ∨ i ∉ A e) (a : Bool) :
    weight (subset A bit a) ≤ L * (Fintype.card β + ((univ.image last).card + 2 * weight P)) := by
  obtain ⟨Q,sz,q⟩ := slot_events o P
  let R (x) := short f last x ∪ Q x
  have sm : weight R ≤ (univ.image last).card + 2 * weight P := by
    refine le_trans ?_ (Nat.add_le_add (short_weight f last) sz)
    rw [weight,weight,weight,← sum_add_distrib]
    exact sum_le_sum fun x _ => card_union_le _ _
  apply le_trans _ (Nat.mul_le_mul_left L (Nat.add_le_add_left sm (Fintype.card β)))
  let d := fun v => if far v then false else a
  apply p d (subset A bit a) R
  refine ⟨fun e i m => h.row _ i (mem_filter.mp m).1,
    fun e => (o.inj h e).mono (filter_subset _ _),?_⟩
  intro e c i m j n l
  obtain ⟨mi,bi⟩ := mem_filter.mp m
  have mj := (mem_filter.mp n).1
  cases c
  · have w := (b e i).resolve_right (not_not.mpr mi)
    rw [bi] at w
    obtain ⟨k,t,x,y⟩ := w j mj l
    refine ⟨k,mem_union_left _ t,?_⟩
    simpa only [Family.coord,d,side,(g e).1,Bool.false_eq_true,if_false] using And.intro x y
  · have ri : f.row i = e := h.row _ _ mi
    have rj : f.row j = e := h.row _ _ mj
    have t := (o.row (ri.trans rj.symm)).mp l
    obtain ⟨k,w,x,z⟩ := q (f.port e).2 i j (by rw [vertex,ri]; rfl)
      (by rw [vertex,rj]; rfl) t (h.event e _ mi _ mj t)
    refine ⟨k,mem_union_right _ w,?_⟩
    simpa only [Family.coord,d,side,(g e).2,if_true] using And.intro x z

end
end Voronoi.LastLeaf
