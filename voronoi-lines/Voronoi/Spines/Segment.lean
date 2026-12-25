import Voronoi.Spines.Nested

/-!
# Reading alternating heights as rows
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

theorem compare (z : Rising m f) (p : i ≤ j) (q : j < m) : f i ≤ f j := by
  rcases p.eq_or_lt with rfl|e
  · exact le_rfl
  · exact (z i j e q).le

def rows {v w : View} (z : Rising (2*n+1) f)
    (a : ∀ i < 2*n+1, (if i%2 = 0 then v.active else w.active) (f i)) :
    Rows v w (f 0) (f (2*n)) n where
  l i := f (2*i)
  u i := f (2*i+1)
  low i h := compare z (Nat.zero_le _) (by omega)
  high i h := compare z (by omega) (by omega)
  both i h := by
    have d := a (2*i) (by omega)
    have e := a (2*i+1) (by omega)
    rw [if_pos (by omega : 2*i%2 = 0)] at d
    rw [if_neg (by omega : (2*i+1)%2 ≠ 0)] at e
    have p := z (2*i) (2*i+1) (by omega) (by omega)
    exact ⟨⟨_,le_rfl,p.le,d⟩,⟨_,p.le,le_rfl,e⟩⟩
  next i h := z _ _ (by omega) (by omega)

theorem aligned (z : Rising (2*n+1+2) f) (a : Alternate (2*n+1+2) A B f)
    (b : ∀ i < 2*n+1+2, f i ≤ M) (p : Slope (Agreement.next f) g n)
    (e : f (g 0) = x.val) (l : i < n) :
    Forked (if i%2 = 0 then A else B) x (Agreement.next f (g i)) := by
  have t := p.2.1 i l
  have c := nested z p l
  rw [e] at c
  rw [← t.2]
  exact fork z a b (by omega) c

end
end Voronoi.Spines
