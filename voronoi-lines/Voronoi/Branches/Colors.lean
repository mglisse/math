import Voronoi.Branches.Hits

/-!
# The colors visible at a node on a marked path
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

open Spans (Tagged Inside)

variable {z : ι → Finset α → β} {H : α × α → Finset γ} {c₀ : β}
/-- The color can occur at a point of the given pair. -/
def Shared (g : ι → Finset α) (p q : ι → γ) (z : ι → Finset α → β)
    (e : α × α) (t : γ) (c : β) :=
  ∃ i S, Tagged g z c i S ∧ e ∈ two S ∧ p i ≤ t ∧ t ≤ q i

/-- There are few colors per pair and point, even when there are
arbitrarily many colors per pair. -/
def Overlap (g : ι → Finset α) (p q : ι → γ) (z : ι → Finset α → β) (L : ℕ) :=
  ∀ e t, ∀ W : Finset β, (∀ c ∈ W, Shared g p q z e t c) → W.card ≤ L

def charge (g : ι → Finset α) (p q : ι → γ) (z : ι → Finset α → β)
    (H : α × α → Finset γ) (c : β) (e : α × α) :=
  (H e).filter fun t => Shared g p q z e t c

omit [Fintype ι] [Fintype γ] in
theorem charges (h : Overlap g p q z L) (H : α × α → Finset γ) (Z : Finset β) :
    (∑ c ∈ Z, ∑ e, (charge g p q z H c e).card) ≤ (∑ e, (H e).card)*L := by
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro e _
  simp_rw [charge,card_filter]
  rw [sum_comm]
  have u (t) (_ : t ∈ H e) : ∑ c ∈ Z, (if Shared g p q z e t c then 1 else 0) ≤ L := by
    rw [← card_filter]
    exact h e t _ fun _ b => (mem_filter.mp b).2
  exact (sum_le_sum u).trans_eq (by simp)

def Required (g : ι → Finset α) (p q : ι → γ) (z : ι → Finset α → β)
    (H : α × α → Finset γ) (c : β) (S : Finset α) (i : ι) :=
  Tagged g z c i S ∧ ∀ e ∈ two S, Meets p q (H e) i

omit [Fintype α] [Fintype ι] [Fintype γ] in
theorem Required.charged (h : Required g p q z H c₀ S i) (m : e ∈ two S) :
    Meets p q (charge g p q z H c₀ e) i := by
  obtain ⟨t,mt,l,r⟩ := h.2 _ m
  exact ⟨t,mem_filter.mpr ⟨mt,i,S,h.1,m,l,r⟩,l,r⟩

end
end Voronoi.Branches
