import Voronoi.RadialKeys.Keys
import Voronoi.RadialKeys.Series

/-!
# One discarded row pays for the starting scale
-/

namespace Voronoi.RadialKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

def anchor (p : Finset S.label → R3 × ℝ) (T : Rows S.label Z n) (e : Z) :=
  (p (T.C e)).1

theorem jump (a : 1 ≤ B) (b : 1000*B*G ≤ K) (g : 1 ≤ G) :
    1000*G ≤ K ∧ 1000 ≤ K :=
  have u : 1000*G ≤ K := by
    linarith only [b,mul_le_mul_of_nonneg_right a (zero_le_one.trans g)]
  ⟨u,by linarith only [g,u]⟩

variable (key : Keys S w η B p) (g : 1 ≤ G) (s : 1000*B*G ≤ K)
    (r : Gaps S.M p T V E L K)
include key g s r

theorem prior (l : e ∈ E) (m : z ∈ E) (eq : V a e = V a z) (lt : i < j) :
    1000*G*w (T.X i e) ≤ T.rad p z j := by
  have v := r.pos _ l i
  have u : w (T.X i e) ≤ B*T.rad p e i := key.gap _ (r.next l i) _ (r.mem l) v
  linarith only [r.later _ _ l _ m eq _ _ lt,mul_le_mul_of_nonneg_right s v.le,
    mul_le_mul_of_nonneg_left u (zero_le_one.trans g)]

theorem initial (l : e ∈ E) (hi : 0 < i.val) : 1000*G*w (T.C e) ≤ T.rad p e i := by
  let j : Fin n := ⟨0,by omega⟩
  have u : w (T.C e) ≤ B*T.rad p e j := by
    rw [Rows.rad,dist_comm]
    exact key.gap _ (r.mem l) _ (r.next l j) (by rw [dist_comm]; exact r.pos _ l j)
  linarith only [r.later false _ l _ l rfl j i (show j < i from hi),
    mul_le_mul_of_nonneg_right s (r.pos _ l j).le,mul_le_mul_of_nonneg_left u (zero_le_one.trans g)]

theorem anchors (l : e ∈ E) (m : z ∈ E) (eq : V a e = V a z) (i : Fin n) :
    1000*G*‖anchor p T e-anchor p T z‖ ≤ T.rad p e i := by
  have j := jump key.large s g
  rw [← dist_eq_norm]
  exact (mul_le_mul j.1 (first (p (T.C e)) (p (T.C z))) dist_nonneg
    (by linarith only [j.2])).trans (r.close _ _ l _ m eq i)

end
end Voronoi.RadialKeys
