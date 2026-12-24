import Voronoi.Spans.Layers

/-!
# Two hypotheses on the colors of the subsets of a mark
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable {z : ι → Finset α → β} {c : β} {H : α × α → Finset ι}

/-- A color can depend on both the mark and the subset kept. -/
def Tagged (g : ι → Finset α) (z : ι → Finset α → β) (c : β)
    (i : ι) (S : Finset α) :=
  S ⊆ g i ∧ 2 ≤ S.card ∧ z i S = c

/-- Within one color, charge distinct subsets to their distinct pairs. -/
def Inside (g : ι → Finset α) (z : ι → Finset α → β) (K : ℕ) :=
  ∀ c, ∀ W : Finset (Finset α), (∀ S ∈ W, ∃ i, Tagged g z c i S) →
    W.card ≤ (support W).card * K

/-- The color can occur at a point of the given pair. -/
def Shared (g : ι → Finset α) (a : ι → ι) (z : ι → Finset α → β)
    (e : α × α) (t : ι) (c : β) :=
  ∃ i S, Tagged g z c i S ∧ e ∈ two S ∧ a i ≤ t ∧ t ≤ i

/-- There are few colors per pair and point, even when there are
arbitrarily many colors per pair. -/
def Overlap (g : ι → Finset α) (a : ι → ι) (z : ι → Finset α → β) (L : ℕ) :=
  ∀ e t, ∀ W : Finset β, (∀ c ∈ W, Shared g a z e t c) → W.card ≤ L

def charge (g : ι → Finset α) (a : ι → ι) (z : ι → Finset α → β)
    (H : α × α → Finset ι) (c : β) (e : α × α) :=
  (H e).filter fun t => Shared g a z e t c

omit [Fintype ι] in
theorem charges (h : Overlap g a z L) (H : α × α → Finset ι) (Z : Finset β) :
    (∑ c ∈ Z, ∑ e, (charge g a z H c e).card) ≤ (∑ e, (H e).card)*L := by
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro e _
  simp_rw [charge,card_filter]
  rw [sum_comm]
  have u (t) (_ : t ∈ H e) : ∑ c ∈ Z, (if Shared g a z e t c then 1 else 0) ≤ L := by
    rw [← card_filter]
    exact h e t _ fun _ b => (mem_filter.mp b).2
  exact (sum_le_sum u).trans_eq (by simp)

def Required (g : ι → Finset α) (a : ι → ι) (z : ι → Finset α → β)
    (H : α × α → Finset ι) (c : β) (S : Finset α) (i : ι) :=
  Tagged g z c i S ∧ ∀ e ∈ two S, Meets a (H e) i

omit [Fintype α] [Fintype ι] in
theorem Required.charged (h : Required g a z H c S i) (m : e ∈ two S) :
    Meets a (charge g a z H c e) i := by
  obtain ⟨t,mt,l,r⟩ := h.2 _ m
  exact ⟨t,mem_filter.mpr ⟨mt,i,S,h.1,m,l,r⟩,l,r⟩

end
end Voronoi.Spans
