import Voronoi.PinnedRows.Unit

/-!
# Measuring a turn from a later reference normal
-/

namespace Voronoi.PinnedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

def tip (T : Table S Z n) (l i : Fin n) (e : Z) := normalAt T i e-normalAt T l e

def turn (T : Table S Z n) (l i : Fin n) (e : Z) := ‖tip T l i e‖

def heading (T : Table S Z n) (l i : Fin n) (e : Z) := Frame.direction (tip T l i e)

namespace Fan
variable (p : Fan T V E L Y K G)
include p

theorem low (m : e ∈ E) (lt : i < l) : slope T i e ≤ K*turn T l i e :=
  p.ring.lower false _ m _ m rfl _ _ lt

theorem upper (m : e ∈ E) (lt : i < l) : turn T l i e ≤ K*slope T i e :=
  p.ring.upper false _ m _ m rfl _ _ lt

theorem positive (m : e ∈ E) (lt : i < l) : 0 < turn T l i e :=
  pos_of_mul_pos_right ((p.ring.pos _ m i).trans_le (p.low m lt)) p.pk.le

theorem size (m : e ∈ E) (lt : i < l) :
    S.d (T.X i e) ≤ K*turn T l i e*S.r (T.X i e) ∧
    turn T l i e*S.r (T.X i e) ≤ K*S.d (T.X i e) := by
  have r := (p.radius m i).le
  have a := mul_le_mul_of_nonneg_right (p.low m lt) r
  have b := mul_le_mul_of_nonneg_right (p.upper m lt) r
  rw [p.slope_r m i] at a
  rw [mul_assoc,p.slope_r m i] at b
  exact ⟨a,b⟩

theorem cap (m : e ∈ E) (lt : i < l) : G*turn T l i e ≤ K := by
  linarith only [mul_le_mul_of_nonneg_left (p.upper m lt) p.pg.le,
    mul_le_mul_of_nonneg_left (p.thin m i) p.pk.le]

end Fan

end
end Voronoi.PinnedRows
