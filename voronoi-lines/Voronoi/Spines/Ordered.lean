import Voronoi.Spines.Equal

/-!
# Contact after a monotone sequence of branching heights
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

theorem ordered (z : Rising (2*(2*n+1)+1+2) f)
    (a : Alternate (2*(2*n+1)+1+2) A B f) (b : ∀ i < 2*(2*n+1)+1+2, f i ≤ M)
    (p : Slope (Agreement.next f) g (2*n+1)) (h : Resolve F G M n) :
    Agreed (2*(2*n+1)+1+2) f (F A) (G B) := by
  have t := (p.2.1 0 (by omega)).1
  have s := (p.2.1 (2*n) (by omega)).1
  let x : Point M := ⟨f (g 0), Nat.lt_succ_of_le (b _ (by omega))⟩
  have m := populated (x := x) (i := g 0) z a b (by omega) rfl
  have l := next_bound z b (by omega : g (2*n) < 2*(2*n+1)+1+2-2)
  have d : ∀ i < 2*n+1,
      (if i%2 = 0 then (along A (F A) x).active else (along B (G B) x).active)
        (Agreement.next f (g i)) := by
    intro i u
    have e := aligned (x := x) z a b p rfl u
    by_cases c : i%2 = 0
    · rw [if_pos c] at e ⊢
      exact e
    rw [if_neg c] at e ⊢
    exact e
  obtain ⟨k,_,v,w,y⟩ := h A B x _ _ m.1 m.2 l (rows p.1 d)
  exact carry (k := k) z (by omega : g 0 < 2*(2*n+1)+1+2) (by omega : g (2*n)+2 < 2*(2*n+1)+1+2)
    v w y

end
end Voronoi.Spines
