import Voronoi.LocalKeys.Tests

/-!
# Changing the metric while preserving the ordered rows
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

/-- We can move core positions closer together. Only the distances
from a later observation to its own core must scale exactly. -/
theorem Gaps.project (r : Gaps M p T V E L K)
    (k : 0 ≤ K) (s : 0 < t)
    (base : ∀ e ∈ E, ∀ z ∈ E,
      t*dist (w (T.C e)) (w (T.C z)) ≤ dist (p (T.C e)) (p (T.C z)))
    (d : ∀ e ∈ E, ∀ i, t*T.rad w e i = T.rad p e i) :
    Gaps M w T V E L K := by
  refine ⟨r.toMarked,?_,?_,?_⟩
  · intro e l i
    exact pos_of_mul_pos_right ((r.pos e l i).trans_eq (d _ l i).symm) s.le
  · intro a e l z m eq i
    apply (mul_le_mul_iff_right₀ s).mp
    rw [mul_left_comm,d e l]
    exact (mul_le_mul_of_nonneg_left (base _ l _ m) k).trans (r.close a _ l _ m eq i)
  intro a e l z m eq i j lt
  apply (mul_le_mul_iff_right₀ s).mp
  rw [mul_left_comm,d e l,d z m]
  exact r.later a _ l _ m eq i j lt

theorem Test.isometry (s : Test M p h L n J K) (k : 0 ≤ K)
    (f : ∀ i ∈ M, ∀ j ∈ M, dist (p i) (p j) = dist (w i) (w j)) :
    Test M w h L n J K := by
  intro Z β _ V E T size g
  apply s size
  refine g.project k zero_lt_one ?_ ?_
  · intro e l z m
    rw [one_mul,f _ (g.mem l) _ (g.mem m)]
  intro e l i
  rw [one_mul,Rows.rad,Rows.rad,f _ (g.next l i) _ (g.mem l)]

end
end Voronoi.LocalKeys
