import Voronoi.RationalGrid.Denominators

/-!
# One common translation to make all values nonnegative
-/

namespace Voronoi.RationalGrid

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {K : Type} {p : α → Form} {z : ι → ℝ}

theorem shift [Fintype γ] (n : γ → ℤ) :
    ∃ B : ℝ, ∃ c : γ → ℕ, ∀ i, (n i : ℝ) + B = (c i : ℝ) := by
  let f (i : γ) := (-n i).toNat
  let b := univ.sup f
  refine ⟨b,fun i => (n i + b).toNat,?_⟩
  intro i
  have t : (-n i).toNat ≤ b := le_sup (f:=f) (mem_univ i)
  have x := Int.toNat_of_nonneg (show 0 ≤ n i + (b : ℤ) by omega)
  exact_mod_cast x.symm

theorem whole [Fintype γ] (q : γ → ℚ) :
    ∃ D B : ℝ, 0 < D ∧ ∃ c : γ → ℕ, ∃ M, (∀ i, c i ≤ M) ∧
      ∀ i, D * (q i : ℝ) + B = (c i : ℝ) := by
  obtain ⟨D,s,n,h⟩ := denominators q
  obtain ⟨B,c,y⟩ := shift n
  exact ⟨D,B,s,c,univ.sup c,fun i => le_sup (f:=c) (mem_univ i),
    fun i => by rw [h i,y i]⟩

end
end Voronoi.RationalGrid
