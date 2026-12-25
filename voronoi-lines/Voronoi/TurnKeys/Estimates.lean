import Voronoi.TurnKeys.Initial

/-!
# Comparing the distance of the keys with the actual change of normal
-/

namespace Voronoi.TurnKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

variable (d₀ : Input S D c p) (s : Sizes M c K) (w : Gaps S.M p T V E L K)
include d₀ s w

theorem own (l : e ∈ E) (u : 0 < i.val) :
    M * dist (normal S (T.C e) (T.l e).1) (p (T.C e)) ≤ 3*T.rad p e i := by
  have b := d₀.near _ (w.mem l) (T.l e).1 ((seen w.toMarked).core _ l).left
  linarith only [initial d₀ s w (a:=false) l l rfl u,mul_le_mul_of_nonneg_left b s.positive.le]

theorem compare (l : e ∈ E) (u : 0 < i.val) (v : Wide S D M p T e i) :
    T.rad p e i ≤ 2*AngularRows.angle (table S T) e i ∧
    AngularRows.angle (table S T) e i ≤ 2*T.rad p e i := by
  let A := normal S (T.X i e) (T.l e).1
  let B := normal S (T.C e) (T.l e).1
  let P := p (T.X i e)
  let Q := p (T.C e)
  change dist P Q ≤ 2*‖A-B‖ ∧ ‖A-B‖ ≤ 2*dist P Q
  rw [← dist_eq_norm]
  have z : M * dist B Q ≤ 3*dist P Q := own d₀ s w l u
  have b : dist A P ≤ 3*scale S D (T.X i e) :=
    d₀.near _ (w.next l i) _ ((seen w.toMarked).outer _ l i).left
  change M*scale S D (T.X i e) ≤ dist P Q at v
  have a : M * dist A P ≤ 3*dist P Q := by
    linarith only [mul_le_mul_of_nonneg_left b s.positive.le,v]
  refine s.pair (w.pos _ l i) ?_ ?_
  · linarith only [a,z,mul_le_mul_of_nonneg_left (dist_triangle A P B) s.positive.le,
      mul_le_mul_of_nonneg_left (dist_triangle_right P B Q) s.positive.le]
  linarith only [a,z,mul_le_mul_of_nonneg_left (dist_triangle_left P Q A) s.positive.le,
    mul_le_mul_of_nonneg_left (dist_triangle A B Q) s.positive.le]

end
end Voronoi.TurnKeys
