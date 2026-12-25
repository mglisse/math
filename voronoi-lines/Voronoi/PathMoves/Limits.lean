import Voronoi.PathMoves.Pinned

/-!
# A fixed choice of separation factor
-/

namespace Voronoi.PathMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

structure Gap (C G ε K : ℝ) : Prop where
  large : 1 ≤ C
  big : 1 ≤ G
  pos : 0 < ε
  start : 16*C*G ≤ K
  jump : 320*C*G ≤ ε*K

theorem gap (c : 1 ≤ C) (g : 1 ≤ G) (a : 0 < ε) : ∃ K, Gap C G ε K :=
  ⟨max (16*C*G) (320*C*G/ε),c,g,a,le_max_left ..,(div_le_iff₀' a).mp (le_max_right ..)⟩

namespace Gap
variable (cfg : Gap C G ε K)
include cfg

theorem mul : 1 ≤ C*G := one_le_mul_of_one_le_of_one_le cfg.large cfg.big

theorem plenty : 2 ≤ K := by linarith only [cfg.mul,cfg.start]

theorem more : 4*C*G ≤ K := by linarith only [cfg.mul,cfg.start]

theorem high : 4*G ≤ K := by
  linarith only [cfg.more,mul_le_mul_of_nonneg_right cfg.large (zero_le_one.trans cfg.big)]

theorem separation {u v : ℝ} (p : 0 < u) (l : K*u ≤ v) :
    5*C*u ≤ ε/16 * (v/(4*G)) := by
  have g : 0 < G := zero_lt_one.trans_le cfg.big
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right cfg.jump p.le,mul_le_mul_of_nonneg_left l cfg.pos.le]

end Gap

end
end Voronoi.PathMoves
