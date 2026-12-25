import Voronoi.SpotBands.Near

/-!
# A bounded number of disjoint contact intervals can cross a radial gap
-/

namespace Voronoi.SpotBands

open Finset Exponent Exponent.Spatial Exponent.Count Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E α ι : Type} [MetricSpace E] {S : Finset E}
variable {f : Anchors.Grid S} {x y z : E} {t s D b C h m : ℕ}
variable {w : E → ℕ} {u : ι → E} {flags : ℕ → E → Bool}
variable {G : ℝ} {A : α × α → Finset ι} {U : Finset (α × α)}
variable {a : s < 4} {r R : ℝ} {T : Finset ι} {V : ι → Finset E}

variable [LinearOrder ι]

theorem few (z : Compatible (Spots.parts f a flags) 0 w)
    (pk : Packing E (16^4+2) D) (p : 0 < r) (y : E) (v : Intervals S w T V) :
    (T.filter (Cross V y r)).card ≤ 6*D := by
  obtain ⟨t,c,d⟩ := near f a flags pk p y
  let W := T.filter (Cross V y r)
  have s := v.sub (show W ⊆ T from filter_subset ..)
  letI : DecidableEq (E × Bool) := Classical.typeDecidableEq _
  have g : ∀ l, (entire (Spots.parts f a flags) W V t l).card < 1 := by
    intro l
    suffices h : entire (Spots.parts f a flags) W V t l = ∅ by simp [h]
    apply eq_empty_of_forall_notMem
    intro i m
    obtain ⟨q,h⟩ := mem_filter.mp m
    obtain ⟨⟨x,mx,lx⟩,b,mb,lb⟩ := (mem_filter.mp q).2
    have e := d b (s.inside _ q mb) x (s.inside _ q mx) ((h b mb).trans (h x mx).symm)
    linarith only [e,lx,lb,dist_triangle b x y]
  by_contra! deny
  obtain ⟨i,m,h⟩ := Orders.Space.outside (D:=D*2) z s g (by unfold W; omega) (S.filter fun x => dist x y ≤ r) (by convert c using 3)
  obtain ⟨x,mx,l⟩ := (mem_filter.mp m).2.1
  exact h x mx (mem_filter.mpr ⟨s.inside _ m mx,l⟩)

end
end Voronoi.SpotBands
