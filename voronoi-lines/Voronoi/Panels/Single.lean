import Voronoi.Panels.Offers

/-!
# One varying side and one fixed side
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

theorem one_band (l : Meet F H M m) (g : Meet G H M n ∨ Meet H G M n) (p : 0 < m)
    (R : Rows v w a b (n*m)) (z : b ≤ M) (P : Panel v F G r c) (x : c ≤ a)
    (h : P.band a = P.band b) (y : Fixed w H a b) (d : 0 < n) :
    Contact v w a b := by
  let T := R.block p
  by_cases e : ∃ i < n, P.rank (T.l i) = P.rank (T.u i)
  · obtain ⟨i,u,q⟩ := e
    have j := T.low i u
    have k := T.high i u
    have f := P.fixed _ _ (x.trans j) (T.inside u) q
    exact (fixed_meet l (R.slice u p) (k.trans z) f (restrict_fixed y j k)).mono j k
  push Not at e
  have o := varying_offers T P x (T.order d) h e
  rcases g with g|g
  · exact match_rows g T z o (right_offers T y)
  exact (match_rows g T.swap z (right_offers T y) o).swap

theorem one_side (l : Meet F G M m) (g : Meet G G M n) (p : 0 < m) (d : 0 < n)
    (R : Rows v w a b (groups r * (n*m))) (z : b ≤ M)
    (P : Panel v F G r a) (y : Fixed w G a b) : Contact v w a b := by
  have pm := Nat.mul_pos d p
  let T := R.block pm
  obtain ⟨i,u,h⟩ := steady_left T P
  have j := T.low i u
  have k := T.high i u
  exact (one_band l (Or.inl g) p (R.slice u pm) (k.trans z) P j h (restrict_fixed y j k) d).mono j k

end
end Voronoi.Panels
