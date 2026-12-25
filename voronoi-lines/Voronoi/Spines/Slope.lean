import Voronoi.Panels.Amounts

/-!
# A monotone string of consecutive dyadic heights
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

def Slope (f g : ℕ → ℕ) (n : ℕ) :=
  Rising n (fun i => f (g i)) ∧
  (∀ i < n, g i < 2*n+1 ∧ g i%2 = i%2) ∧
  ∀ i, i+1 < n → (g (i+1) = g i + 1 ∨ g i = g (i+1) + 1)

/-- The longer part of the valley, in order of increasing height. -/
theorem select (n : ℕ) (o : n%2 = 1)
    (p : ∀ i, i+2 < 2*n+1 → f (i+1) ≤ max (f i) (f (i+2)))
    (e : ∀ i, i+1 < 2*n+1 → f i ≠ f (i+1)) :
    ∃ g, Slope f g n := by
  by_cases h : ∃ t < n, f t < f (t+1)
  · obtain ⟨t,a,y⟩ := h
    refine ⟨fun i => n+1+i, increasing ?_,fun i h => by dsimp; omega,
      fun i _ => Or.inl rfl⟩
    intro i hi
    exact climb p e y (j:=n+1+i) (by omega) (by omega)
  push Not at h
  refine ⟨fun i => n-1-i, increasing ?_,fun i h => by dsimp; omega,
    fun i hi => Or.inr (by dsimp; omega)⟩
  intro i hi
  let j := n-1-(i+1)
  have := h j (by unfold j; omega)
  have := e j (by unfold j; omega)
  have x : n-1-i = j+1 := by unfold j; omega
  dsimp only
  rw [x]
  change f (j+1) < f j
  omega

end
end Voronoi.Spines
