import Voronoi.Panels.Contact

/-!
# Offering a height or a change on each row
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

theorem left_offers (R : Rows v w a b n) (h : Fixed v F a b) : Offers R v F := by
  obtain ⟨S,u,f⟩ := h
  refine ⟨S,u,fun i l => ?_⟩
  obtain ⟨t,x,y,g⟩ := (R.both i l).1
  exact ⟨t,f _ ((R.low i l).trans x) (y.trans (R.high i l)) g,x,y⟩

theorem right_offers (R : Rows v w a b n) (h : Fixed w G a b) : Offers R w G :=
  left_offers R.swap h

theorem fixed_meet (e : Meet F G M n) (R : Rows v w a b n) (h : b ≤ M)
    (x : Fixed v F a b) (y : Fixed w G a b) : Contact v w a b :=
  match_rows e R h (left_offers R x) (right_offers R y)

theorem restrict_fixed (z : Fixed v F a b) (l : a ≤ i) (h : j ≤ b) : Fixed v F i j := by
  obtain ⟨S,u,f⟩ := z
  exact ⟨S,fun t x => u t (l.trans x),fun t x y => f t (l.trans x) (y.trans h)⟩

theorem varying_offers (R : Rows v w a b n) {z : View}
    (P : Panel z F G r c) (l : c ≤ a) (d : a ≤ b) (q : P.band a = P.band b)
    (chg : ∀ i < n, P.rank (R.l i) ≠ P.rank (R.u i)) :
    Offers R z G := by
  obtain ⟨S,h,m⟩ := P.varying a b l d q
  refine ⟨S,h,fun i t => ?_⟩
  obtain ⟨x,a,b,c⟩ := m _ _ (R.low i t) (R.inside t) (R.high i t)
    (lt_of_le_of_ne (P.mono (R.inside t)) (chg i t))
  exact ⟨x,a,b.le,c⟩

end
end Voronoi.Panels
