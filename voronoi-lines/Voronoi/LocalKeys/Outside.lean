import Voronoi.LocalKeys.Inside

/-!
# After a large observation the outer coordinate suffices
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

theorem Gaps.outside (r : Gaps M (both p w) T V E L K)
    (k : 0 ≤ K) (cap : ∀ i j, dist (w i) (w j) < R)
    (large : ∀ e ∈ E, ∀ i, R ≤ T.rad (both p w) e i) :
    Gaps M p T V E L K := by
  refine r.project k zero_lt_one ?_ ?_
  · intro e _ z _
    rw [one_mul]
    exact le_max_left ..
  intro e m i
  rw [one_mul]
  exact (Overlay.left (cap (T.X i e) (T.C e)) (large _ m i)).symm

theorem Gaps.terminal {T : Rows α Z (b+c)} (r : Gaps M p T V E L K) (k : 1 ≤ K)
    (m : e ∈ E) (l : ¬ ∀ i, T.rad p e (first b c i) < R) (j : Fin c) :
    R ≤ T.rad p e (last b c j) := by
  push Not at l
  obtain ⟨i,d⟩ := l
  exact d.trans ((le_mul_of_one_le_left (r.pos _ m _).le k).trans
    (r.later false _ m _ m rfl _ _ (before i j)))

end
end Voronoi.LocalKeys
