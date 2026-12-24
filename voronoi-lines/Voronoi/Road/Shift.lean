import Voronoi.Road.Inner

/-!
# Recentering a group preserves its weighted annulus test
-/

namespace Voronoi.Road

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Breadth Travel
open Synchrony

theorem shift (P : Angles χ) (Y : Sample R3 χ)
    (v : Range (P.atQ (levels Y.n)) Y T D U) (d : Inner P f g m)
    (fit : ∀ i ∈ Y.M, ∀ x ∈ i, dist (Y.Q i x) O ≤ 2*D) :
    Tandem.Draw R3 (f (levels Y.n)) (gap P) (g (levels Y.n)) m Y := by
  obtain ⟨c,l,w⟩ := d (Y.inUnits O one_pos) T D U (v.patch fit)
  refine ⟨c,l,?_⟩
  intro F h ne col
  obtain ⟨r,t,k⟩ := w F h ne col
  have e (i) : Guard.band (Y.inUnits O one_pos) i = Guard.band Y i :=
    congrArg Dyadic.idx (div_one (Y.r i))
  refine ⟨r,t,?_⟩
  intro i m j n a
  exact (e i).symm.trans ((k _ m _ n a).trans (e j))

end
end Voronoi.Road
