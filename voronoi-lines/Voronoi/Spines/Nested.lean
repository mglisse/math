import Voronoi.Spines.Slope

/-!
# The selected blocks contain a single point
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

theorem neighbors (z : Rising m f) (s : i+2 < m) (h : Agreement.next f i ≤ k) :
    row k (f i) = row k (f (i+1)) :=
  (divides (z i (i+2) (by omega) s)).same (z _ (i+1) (by omega) (by omega)).le
    (z _ _ (by omega) s).le h

theorem nested (z : Rising (2*n+1+2) f) (p : Slope (Agreement.next f) g n)
    (l : i < n) :
    row (Agreement.next f (g i)) (f (g i)) =
    row (Agreement.next f (g i)) (f (g 0)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := p.1 i (i+1) (by omega) l
    have e := (p.2.1 _ (by omega : i < n)).1
    have d := (p.2.1 _ l).1
    refine Eq.trans ?_ (later (ih (by omega)) h.le)
    rcases p.2.2 i l with q|q
    · exact Eq.trans (congrArg (fun t => row (Agreement.next f (g (i+1))) (f t)) q)
        (neighbors z (by omega : g i + 2 < 2*n+1+2) h.le).symm
    rw [q]
    exact neighbors z (by omega) le_rfl

theorem fork (z : Rising m f) (a : Alternate m A B f) (b : ∀ i < m, f i ≤ M)
    (l : i+2 < m) (e : row (Agreement.next f i) (f i) = row (Agreement.next f i) x.val) :
    Forked (if i%2 = 0 then A else B) x (Agreement.next f i) := by
  have y := a (i+2) l
  rw [show (i+2)%2 = i%2 by omega] at y
  exact ⟨_,a i (by omega),_,y,z i _ (by omega) l,b _ l,rfl,e⟩

theorem populated (z : Rising m f) (a : Alternate m A B f) (b : ∀ i < m, f i ≤ M)
    (l : i+2 < m) (e : row (Agreement.next f i) (f i) = row (Agreement.next f i) x.val) :
    Occupied A x (Agreement.next f i) ∧ Occupied B x (Agreement.next f i) := by
  have h := (neighbors z l (le_refl _)).symm.trans e
  rcases opposite (i:=i) a (by omega) with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨located u (b _ (by omega)) e,located v (b _ (by omega)) h⟩
  exact ⟨located v (b _ (by omega)) h,located u (b _ (by omega)) e⟩

end
end Voronoi.Spines
