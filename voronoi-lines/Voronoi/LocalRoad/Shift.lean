import Voronoi.LocalRoad.Inner

/-!
# Recentering thin marks preserves the comparison
-/

namespace Voronoi.LocalRoad

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f f₀ g₀ x y : ℕ → ℕ} {V : ℕ → Motion χ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ N₀ : ℕ}

theorem shiftThin (a : Travel.Thin S T) (O : R3) :
    Travel.Thin (S.inUnits O one_pos) T := by
  have d (i) : (S.inUnits O one_pos).d i = S.d i := div_one _
  refine ⟨a.pos,?_,?_,?_⟩
  · intro i hi
    rw [d]
    exact a.little i hi
  · intro i hi x hx y hy
    rw [d, Bundle.translated_foot, Bundle.translated_foot, sub_sub_sub_cancel_right]
    exact a.width i hi x hx y hy
  intro i hi x hx y hy
  rw [d]
  exact a.lines i hi x hx y hy

theorem shift (P : Angles χ) (Y : Sample R3 χ)
    (v : Range (P.atQ (levels Y.n)) Y T D U) (thin : Travel.Thin Y T)
    (d : Inner P f g₀ m)
    (fit : ∀ i ∈ Y.M, ∀ x ∈ i, dist (Y.Q i x) O ≤ 2*D) :
    Tandem.Draw R3 (f (levels Y.n)) (Road.gap P) (g₀ (levels Y.n)) m Y := by
  obtain ⟨c,l,w⟩ := d (Y.inUnits O one_pos) T D U (v.patch fit) (shiftThin thin O)
  refine ⟨c,l,?_⟩
  intro F h ne col
  obtain ⟨r,t,k⟩ := w F h ne col
  have e (i) : Guard.band (Y.inUnits O one_pos) i = Guard.band Y i :=
    congrArg Dyadic.idx (div_one (Y.r i))
  refine ⟨r,t,?_⟩
  intro i m j n a
  exact (e i).symm.trans ((k _ m _ n a).trans (e j))

end
end Voronoi.LocalRoad
