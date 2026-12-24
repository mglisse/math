import Voronoi.Deadline.Interval

/-!
# Counting disjoint selections
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date u)} {A : β → Finset ι}

variable [Fintype α] [Fintype β]

theorem bit_price (s : Schedule f last) (h : Separate f last A P)
    (p : f.Priced L) {bit : β → ι → Bool}
    (b : ∀ e i, Works f last A e i (bit e i) ∨ i ∉ A e) (a : Bool) :
    weight (subset A bit a) ≤ L * (Fintype.card β + ((univ.image last).card + 2 * weight P)) := by
  obtain ⟨Q,sz,q⟩ := far_events s (fun _ => a) P
  let R (x) := short f last x ∪ Q x
  have sm : weight R ≤ (univ.image last).card + 2 * weight P := by
    refine le_trans ?_ (Nat.add_le_add (short_weight f last) sz)
    rw [weight,weight,weight,← sum_add_distrib]
    exact sum_le_sum fun x _ => card_union_le _ _
  apply le_trans _ (Nat.mul_le_mul_left L (Nat.add_le_add_left sm (Fintype.card β)))
  apply p (fun _ => a) (subset A bit a) R
  refine ⟨fun e i m => h.row _ i (mem_filter.mp m).1,
    fun e => (h.unique e).mono (filter_subset _ _),?_⟩
  intro e c i m j n l
  obtain ⟨mi,bi⟩ := mem_filter.mp m
  have mj := (mem_filter.mp n).1
  cases c
  · have w := (b e i).resolve_right (not_not.mpr mi)
    rw [bi] at w
    obtain ⟨k,g,x,y⟩ := w j mj l
    exact ⟨k,mem_union_left _ g,x,y⟩
  · obtain ⟨k,g,x,y⟩ := q _ i j (by rw [vertex,h.row _ _ mi]; rfl)
      (by rw [vertex,h.row _ _ mj]; rfl) l (h.event e _ mi _ mj l)
    exact ⟨k,mem_union_right _ g,x,y⟩

def bill (L M Z : ℕ) := 4 * L * (M+Z)

/-- The counting argument only needs this bound on separated
observations. The coordinates used to prove it may use a different clock. -/
def Budget (f : Family u α β) (last : ι → ι) (L M : ℕ) :=
  ∀ ⦃A : β → Finset ι⦄ ⦃P : α → Finset (Date u)⦄, Separate f last A P →
    weight A ≤ bill L M (weight P)

theorem disjoint (s : Schedule f last) (h : Separate f last A P) (p : f.Priced L)
    (m : Fintype.card β + (univ.image last).card ≤ M) :
    weight A ≤ bill L M (weight P) := by
  choose bit g using works s h
  rw [← together A bit]
  refine (Nat.add_le_add (bit_price s h p g false) (bit_price s h p g true)).trans ?_
  unfold bill
  have k := Nat.mul_le_mul_left L m
  nlinarith

end
end Voronoi.Deadline
