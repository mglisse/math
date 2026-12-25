import Voronoi.Spines.Lift

/-!
# Equal adjacent heights give an immediate common cut
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

theorem adjacent (z : Rising m f) (a : Alternate m A B f) (b : ∀ i < m, f i ≤ M)
    (l : i+3 < m) (e : Agreement.next f i = Agreement.next f (i+1))
    (p : Mark F M) (q : Mark G M) : Agreed m f (F A) (G B) := by
  let x : Point M := ⟨f i, Nat.lt_succ_of_le (b i (by omega))⟩
  have y := fork (x := x) (i := i) z a b (by omega) rfl
  have u := fork (x := x) (i := i+1) z a b l
    (neighbors z (by omega : i+2 < m) e.le).symm
  have h := next_bound z b (by omega : i < m-2)
  rw [← e] at u
  refine carry z (by omega : i < m) (by omega : i+2 < m) (le_refl _) ?_ ?_ <;>
    by_cases c : i%2 = 0
  · rw [if_pos c] at y
    exact p A x (Agreement.next f i) h y
  · rw [if_pos (by omega : (i+1)%2 = 0)] at u
    exact p A x (Agreement.next f i) h u
  · rw [if_neg (by omega : (i+1)%2 ≠ 0)] at u
    exact q B x (Agreement.next f i) h u
  · rw [if_neg c] at y
    exact q B x (Agreement.next f i) h y

end
end Voronoi.Spines
