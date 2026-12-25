import Voronoi.TurnKeys.Magnitudes

/-!
# Skipping the first row controls the starting scale on both edges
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

theorem initial (l : e ∈ E) (m : z ∈ E) (eq : V a e = V a z) (u : 0 < i.val) :
    M * scale S D (T.C z) ≤ T.rad p e i := by
  let k : Fin n := ⟨0,by omega⟩
  have v := w.pos z m k
  have b : scale S D (T.C z) ≤ 4000*T.rad p z k := by
    rw [Rows.rad,dist_comm]
    exact d₀.ratio _ (w.mem m) _ (w.next m k) (by rwa [dist_comm])
  exact (mul_le_mul_of_nonneg_left b s.positive.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right s.wide v.le,
      w.later a z m e l eq.symm k i (show k < i from u),mul_pos s.positive v])

theorem origin (l : e ∈ E) (m : z ∈ E) (eq : V a e = V a z) (u : 0 < i.val) :
    M * dist (normal S (T.C z) (T.l z).1) (p (T.C e)) ≤ 4*T.rad p e i := by
  have v := seen w.toMarked
  have b := d₀.near _ (w.mem m) _ (show (T.l z).1 ∈ T.C z from (v.core _ m).left)
  refine (mul_le_mul_of_nonneg_left (dist_triangle _ (p (T.C z)) _) s.positive.le).trans ?_
  rw [dist_comm (p (T.C z))]
  linarith only [initial d₀ s w l m eq u,mul_le_mul_of_nonneg_left b s.positive.le,
    w.close a _ l _ m eq i,mul_le_mul_of_nonneg_right s.gap
      (dist_nonneg (x:=p (T.C e)) (y:=p (T.C z)))]

end
end Voronoi.TurnKeys
