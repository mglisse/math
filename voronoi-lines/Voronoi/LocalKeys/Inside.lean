import Voronoi.LocalKeys.Branches

/-!
# The inner rows of a product belong to one fiber
-/

namespace Voronoi.LocalKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {T : Rows α Z n}

variable [MetricSpace U] [MetricSpace Y]

theorem Gaps.inside [Fintype Z] (r : Gaps M (both p w) T V E L K)
    (k : 1 ≤ K) (l : 0 < n) (size : Size Z h)
    (sep : ∀ i j, p i ≠ p j → R ≤ dist (p i) (p j))
    (small : ∀ e ∈ E, ∀ i, T.rad (both p w) e i < R)
    (fees : ∀ i ∈ M, Test (Overlay.fiber M p i) w h L n D K) :
    ThinAt V E D := by
  have eq (e) (m : e ∈ E) (i) : p (T.X i e) = p (T.C e) := tiny sep (small e m i)
  have f : Gaps M w T V E L K := by
    refine r.project (zero_le_one.trans k) zero_lt_one ?_ ?_
    · intro e _ z _
      rw [one_mul]
      exact le_max_right ..
    intro e m i
    rw [one_mul,Rows.rad,Rows.rad,both,both,Prod.dist_eq]
    dsimp only
    rw [eq e m i,dist_self,max_eq_right dist_nonneg]
  refine together (p ∘ T.C) ?_ ?_
  · intro a e m z u d
    refine tiny (w:=w) (i:=T.C e) (j:=T.C z) sep (lt_of_le_of_lt ?_ (small e m ⟨0,l⟩))
    exact (le_mul_of_one_le_left dist_nonneg k).trans (r.close a _ m _ u d _)
  intro F s ne same
  obtain ⟨z,u⟩ := ne
  have g := f.sub s
  apply fees _ (g.mem u) size (E:=F) (T:=T) (V:=V)
  refine ⟨⟨g.copies,?_,?_⟩,g.pos,g.close,g.later⟩
  · intro e m
    exact mem_occurrences.mpr ⟨mem_filter.mpr ⟨g.mem m,same e m z u⟩,
      (mem_occurrences.mp (g.core _ m)).2⟩
  intro e m i
  exact mem_occurrences.mpr ⟨mem_filter.mpr ⟨g.next m i,(eq e (s m) i).trans (same e m z u)⟩,
    (mem_occurrences.mp (g.step _ m i)).2⟩

end
end Voronoi.LocalKeys
