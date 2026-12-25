import Voronoi.RationalGrid.Order

/-!
# Clearing denominators in a finite family
-/

namespace Voronoi.RationalGrid

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {K : Type} {p : α → Form} {z : ι → ℝ}

theorem clear_one (q : ℚ) (D : ℕ) (u : q.den ∣ D) :
    ∃ n : ℤ, (D : ℝ) * (q : ℝ) = (n : ℝ) := by
  obtain ⟨b,rfl⟩ := u
  refine ⟨b*q.num,?_⟩
  have n : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Rat.cast_def,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp

theorem denominators [Fintype γ] (q : γ → ℚ) :
    ∃ D : ℝ, 0 < D ∧ ∃ n : γ → ℤ, ∀ i, D * (q i : ℝ) = (n i : ℝ) := by
  let d (i : γ) := (q i).den
  let D := ∏ i, d i
  have b : 0 < D := prod_pos fun i _ => (q i).den_pos
  choose n v using fun i => clear_one (q i) D (dvd_prod_of_mem d (mem_univ i))
  exact ⟨D,by exact_mod_cast b,n,v⟩

end
end Voronoi.RationalGrid
