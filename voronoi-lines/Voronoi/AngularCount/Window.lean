import Voronoi.Log.Sparsity

/-!
# A line appearing in a time window charges one endpoint
-/

namespace Voronoi.AngularCount

open Finset Exponent Exponent.Count Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β : Type} {m n h k q l : ℕ} {a b c d t x y z : α} {E : Finset (α × α)}
variable {r : α → ℕ} {w : α → α → ℝ} {p u : α → ℝ} {s v J : ℝ}

variable {V : Finset α}

/-- At the charged event c is the immediate predecessor, among
the lines present at that time, of the line h whose event it is. -/
def Precedes (V : Finset α) (r : α → ℕ) (p u : α → ℝ) (c y : α) (s : ℝ) :=
  c ∈ V ∧ r c < r y ∧ p c ≤ s ∧ s ≤ u c ∧
  ∀ x ∈ V, r c < r x → p x ≤ s → s ≤ u x → r y ≤ r x

theorem unique (inj : Function.Injective r) (a : Precedes V r p u c y s)
    (b : Precedes V r p u d y s) : c = d := by
  apply inj
  exact le_antisymm (le_of_not_gt fun l =>
      a.2.1.not_ge (b.2.2.2.2 _ a.1 l a.2.2.1 a.2.2.2.1))
    (le_of_not_gt fun l =>
      b.2.1.not_ge (a.2.2.2.2 _ b.1 l b.2.2.1 b.2.2.2.1))

def atTime (p u : α → ℝ) (y : α) (bit : Bool) := if bit then p y else u y

/-- Among all later lines meeting the open window, take the first in
the order. An endpoint of its interval must lie inside the window. -/
theorem charge (mem : c ∈ V) (start : p c ≤ s) (stop : v ≤ u c)
    (meets : ∃ y ∈ V, r c < r y ∧ p y < v ∧ s < u y)
    (no : ∀ y ∈ V, r c < r y → p y ≤ s → v ≤ u y → False) :
    ∃ y ∈ V, ∃ bit, atTime p u y bit ∈ Set.Ioo s v ∧
      Precedes V r p u c y (atTime p u y bit) := by
  let W := V.filter (fun y => r c < r y ∧ p y < v ∧ s < u y)
  obtain ⟨a,m,d⟩ := meets
  obtain ⟨y,e,f⟩ := exists_min_image W r ⟨a,mem_filter.mpr ⟨m,d⟩⟩
  obtain ⟨my,l,h,k⟩ := mem_filter.mp e
  have some : ∃ bit, atTime p u y bit ∈ Set.Ioo s v := by
    rcases lt_or_ge s (p y) with q|q
    · exact ⟨true,q,h⟩
    · exact ⟨false,k,lt_of_not_ge (no _ my l q)⟩
  obtain ⟨z,g⟩ := some
  refine ⟨y,my,z,g,mem,l,start.trans g.1.le,g.2.le.trans stop,?_⟩
  intro x mx a b d
  exact f x (mem_filter.mpr ⟨mx,a,b.trans_lt g.2,g.1.trans_le d⟩)

end
end Voronoi.AngularCount
