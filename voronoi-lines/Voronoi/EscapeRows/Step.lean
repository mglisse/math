import Voronoi.EscapeRows.Size

/-!
# Converting diameter gaps between windows to radial movement
-/

namespace Voronoi.EscapeRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

structure Gap (G ε K : ℝ) : Prop where
  large : 1 ≤ G
  bigger : G ≤ K
  pos : 0 < ε
  wide : 4000*G ≤ ε*K

theorem gap (pg : 1 ≤ G) (pe : 0 < ε) : ∃ K, Gap G ε K :=
  ⟨max G (4000*G/ε),pg,le_max_left ..,pe,(div_le_iff₀' pe).mp (le_max_right ..)⟩

theorem step (p : Series T V E L w Y K) (cfg : Gap G ε K)
    (win : Windows s) (f : Free T w Y G s E s₀) (m : e ∈ E) (u : z ∈ E)
    (eq : V a e = V a z) (lt : a₁ < a₂) (o a' : Bool) :
    ‖contact (row T s s₀) a₁ e o-Y z‖ ≤
      ε/16*RadialMoves.step (row T s s₀) Y a₂ z a' := by
  obtain ⟨j,t⟩ := f a₂ _ u a'
  let i := s a₁ (s₀ a₁ e)
  have w : i < s a₂ j := win lt _ _
  have l := (p.later _ _ m _ u eq _ _ w).trans t.le
  refine (le_add_of_nonneg_right (S.positive_d _ (p.outer _ m i).mem).le).trans
    ((size p (cfg.large.trans cfg.bigger) m u eq i o).trans ?_)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le cfg.large)
  change G*(203*_ ) ≤ G*(ε/16*RadialMoves.step T Y (s a₂ (s₀ a₂ z)) z a')
  have d := mul_pos (zero_lt_one.trans_le cfg.large) (p.pos m i)
  linarith only [mul_le_mul_of_nonneg_left l cfg.pos.le,
    mul_le_mul_of_nonneg_right cfg.wide (p.pos m i).le,d]

end
end Voronoi.EscapeRows
