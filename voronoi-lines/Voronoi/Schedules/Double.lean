import Voronoi.Schedules.Visits

/-!
# Doubling the inspection count while preserving acyclicity
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F X : Type} {m i j t : ℕ} {p : Plan A F m}
variable {u v w : Copy A F} {z : A × F} {ξ η : Words A F}
variable [Fintype A]
variable [Fintype F]

def nextVisit (p : Plan A F m) := dates (2*m) (reading p)

theorem overlap (a : nextVisit p v 0 ≤ nextVisit p w (2*m-1)) :
    key p (word v) (p.first (base v)) 0 ≤
      key p (word w) (p.first (base w)) (Fintype.card A+2) := by
  have pm := p.pos
  have h := dates_le (by omega : 0 < 2*m) (by omega : 2*m-1 < 2*m) a
  simpa [reading,stop,mirror,pm,show ¬2*m-1 < m by omega,Plan.first] using h

theorem compatible (a : present (nextVisit p) (2*m) t v)
    (b : present (nextVisit p) (2*m) t w)
    (l : p.last z < p.first (base v)) (r : p.last z < p.first (base w)) :
    word v z = word w z := by
  have k := agree (overlap (a.1.trans b.2)) (overlap (b.1.trans a.2)) l r
  rw [digit_at,digit_at] at k
  exact (Fintype.equivFin A).injective (Fin.ext (Nat.succ.inj k))

/-- The inspection schedule doubling of Dhulipala and Gowda (Lemma 3),
encoded as an order on words with a prefix comparison for forests. -/
def Plan.double [AddCommGroup A] (p : Plan A F m) : Plan A (Next A F) (2*m) where
  pos := Nat.mul_pos (by decide) p.pos
  link := p.lift
  visit := nextVisit p
  unique a b e := dates_inj a b e
  separate a b l j := dates_lt (l.trans j) j (sorted a b l j)
  trees _ := branch (fun _ _ a b _ l r => compatible a b l r)

end
end Voronoi.Schedules
