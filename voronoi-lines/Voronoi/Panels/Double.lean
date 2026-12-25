import Voronoi.Panels.Single

/-!
# Alternating changes on both sides or one stable side
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

theorem bands (l : Meet F F M m) (t : Meet F G M k) (g : Meet G G M n)
    (pm : 0 < m) (pk : 0 < k) (pn : 0 < n)
    (R : Rows v w a b (n*(k*m))) (z : b ≤ M) (P : Panel v F G r c) (Q : Panel w F G r c)
    (x : c ≤ a) (h : P.band a = P.band b) (y : Q.band a = Q.band b) :
    Contact v w a b := by
  have d := Nat.mul_pos pk pm
  let T := R.block d
  by_cases e : ∃ i < n, Q.rank (T.l i) = Q.rank (T.u i)
  · obtain ⟨i,u,q⟩ := e
    have j := T.low i u
    have a1 := T.high i u
    have a2 := Q.fixed _ _ (x.trans j) (T.inside u) q
    have a3 := le_antisymm (P.up (T.inside u))
      ((P.up a1).trans (h.ge.trans (P.up j)))
    exact (one_band l (Or.inr t) pm (R.slice u d) (a1.trans z) P (x.trans j) a3 a2 pk).mono j a1
  by_cases f : ∃ i < n, P.rank (T.l i) = P.rank (T.u i)
  · obtain ⟨i,u,q⟩ := f
    have j := T.low i u
    have a1 := T.high i u
    have a2 := P.fixed _ _ (x.trans j) (T.inside u) q
    have a3 := le_antisymm (Q.up (T.inside u))
      ((Q.up a1).trans (y.ge.trans (Q.up j)))
    exact (one_band l (Or.inr t) pm (R.slice u d).swap (a1.trans z)
      Q (x.trans j) a3 a2 pk).swap.mono j a1
  push Not at e f
  exact match_rows g T z (varying_offers T P x (T.order pn) h f)
    (varying_offers T Q x (T.order pn) y e)

theorem two_sides (l : Meet F F M m) (t : Meet F G M k) (g : Meet G G M n)
    (pm : 0 < m) (pk : 0 < k) (pn : 0 < n)
    (R : Rows v w a b (groups r * (n*(k*m)))) (z : b ≤ M)
    (P : Panel v F G r a) (Q : Panel w F G r a) : Contact v w a b := by
  have d := Nat.mul_pos pn (Nat.mul_pos pk pm)
  let T := R.block d
  obtain ⟨i,u,h,y⟩ := steady T P Q
  have j := T.low i u
  have a1 := T.high i u
  exact (bands l t g pm pk pn (R.slice u d) (a1.trans z) P Q j h y).mono j a1

end
end Voronoi.Panels
