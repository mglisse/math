import Voronoi.Exponent.Pressure

/-!
# Finding an uncovered point of a line at the largest missing scale
-/

namespace Voronoi.Farthest

open Finset
open scoped Classical
noncomputable section

variable {α β E : Type} [PseudoMetricSpace E] {V U : Finset α} {x y z : α} {a b : ℝ}
variable {f : α → β} {Z : α → E} {r : α → ℕ} {m n : ℕ}

/-- Distances only compare points associated to the same label. We include
the label in the query so there is no need to identify coincident points. -/
def Seen (f : α → β) (Z : α → E) (U : Finset α) (x : α) (a : ℝ) :=
  ∃ y ∈ U, f y = f x ∧ dist (Z x) (Z y) ≤ a

theorem Seen.mono (h : Seen f Z U x a) (l : a ≤ b) : Seen f Z U x b := by
  obtain ⟨y,m,e,t⟩ := h
  exact ⟨y,m,e,t.trans l⟩

theorem farther (f : α → β) (Z : α → E) (U : Finset α) (x y : α) :
    (∀ a, Seen f Z U x a → Seen f Z U y a) ∨ (∀ a, Seen f Z U y a → Seen f Z U x a) := by
  by_cases h : ∀ a, Seen f Z U x a → Seen f Z U y a
  · exact .inl h
  push Not at h
  obtain ⟨a,p,q⟩ := h
  right
  intro b g
  exact p.mono (le_of_not_gt fun l => q (g.mono l.le))

def Covers (f : α → β) (Z : α → E) (V U : Finset α) (a : ℝ) :=
  ∀ x ∈ V, Seen f Z U x a

theorem farthest (f : α → β) (Z : α → E) (U : Finset α) (ne : V.Nonempty) :
    ∃ x ∈ V, ∀ a, Seen f Z U x a → Covers f Z V U a := by
  induction V using Finset.induction_on with
  | empty => exact (not_nonempty_empty ne).elim
  | @insert x V _ ih =>
    by_cases v : V.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp v,insert_empty_eq]
      exact ⟨x,mem_singleton_self _,fun _ h _ m => (mem_singleton.mp m).symm ▸ h⟩
    obtain ⟨y,m,p⟩ := ih v
    rcases farther f Z U x y with q|q
    · refine ⟨x,mem_insert_self ..,?_⟩
      intro a h z hz
      rcases mem_insert.mp hz with rfl|e
      · exact h
      exact p _ (q _ h) _ e
    refine ⟨y,mem_insert_of_mem m,?_⟩
    intro a h z hz
    rcases mem_insert.mp hz with rfl|e
    · exact q _ h
    exact p _ h _ e

/-- At every scale with a missed point, the next chosen point is also missed. -/
theorem next (f : α → β) (Z : α → E) (sub : U ⊂ V) :
    ∃ x ∈ V, x ∉ U ∧ ∀ a, 0 ≤ a → Seen f Z U x a → Covers f Z V U a := by
  obtain ⟨x,h,n⟩ := exists_of_ssubset sub
  obtain ⟨y,m,u⟩ := farthest f Z U (V:=V \ U) ⟨x,mem_sdiff.mpr ⟨h,n⟩⟩
  refine ⟨y,(mem_sdiff.mp m).1,(mem_sdiff.mp m).2,?_⟩
  intro a pos p z l
  by_cases b : z ∈ U
  · exact ⟨z,b,rfl,(dist_self _).le.trans pos⟩
  exact u a p _ (mem_sdiff.mpr ⟨l,b⟩)

end
end Voronoi.Farthest
