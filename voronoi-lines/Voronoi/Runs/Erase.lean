import Voronoi.Runs.Count

/-!
# Erasing the names when their ranges are disjoint
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : β × β → Finset ι} {E F : Finset (β × β)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ} {f : β → α}

def edge (f : β → α) (e : β × β) := (f e.1,f e.2)

def Before (s t : Finset ι) := ∀ i ∈ s, ∀ j ∈ t, i < j

/-- Different names of one pair have disjoint time ranges. -/
def DisjointRuns (f : β → α) (E : Finset (β × β)) (A : β × β → Finset ι) :=
  ∀ e ∈ E, ∀ g ∈ E, edge f e = edge f g → e ≠ g →
    Before (A e) (A g) ∨ Before (A g) (A e)

omit [Fintype α] in
theorem injective (l : DisjointRuns f E A) (q : 2 ≤ b) (s : F ⊆ E) (m : Many F A b) :
    Set.InjOn (edge f) ↑F := by
  obtain ⟨x,h,r⟩ := m
  have meet (e g : F) : ¬ Before (A e) (A g) := by
    intro w
    let i : Fin b := ⟨0,by omega⟩
    let j : Fin b := ⟨1,by omega⟩
    exact (r i j (show i < j from Nat.zero_lt_succ _) g e).not_ge (w _ (h j e) _ (h i g)).le
  intro e he g hg u
  by_contra v
  exact (l _ (s he) _ (s hg) u v).elim (meet ⟨_,he⟩ ⟨_,hg⟩) (meet ⟨_,hg⟩ ⟨_,he⟩)

theorem erase (l : DisjointRuns f E A) (q : 2 ≤ b)
    (test : ∀ F ⊆ E, Many F A b → Cheap (F.image (edge f)) D) : Test f E A b D := by
  intro F s m rate
  have z := test F s m rate
  rw [sum_image (injective l q s m)] at z
  exact z

theorem count (size : T.card ≤ 2^h) (q : 2 ≤ b) (w : Inside E A T)
    (p : Valid P T) (c : Charged E A (P ∘ f)) (l : DisjointRuns f E A)
    (test : ∀ F ⊆ E, Many F A b → Cheap (F.image (edge f)) D) :
    mass E A ≤ factor b h * E.card + factor b h * D * weight P :=
  estimate size (by omega : 0 < b) w p c (erase l q test)

end
end Voronoi.Runs
