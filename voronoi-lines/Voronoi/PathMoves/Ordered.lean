import Voronoi.PathMoves.Stays

/-!
# Returning at one endpoint also orders the incident lengths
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

variable (p : NodeRows.Bound T V E L w Y r C K) (cfg : Gap C G ε K)
variable (f : ∀ e ∈ E, Fixed T Y r G e)
include p cfg f

theorem close (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (i : Fin n) :
    G*‖Y e-Y z‖ ≤ assigned T w i e := by
  rw [← dist_eq_norm]
  linarith only [small p cfg f m i,p.close _ _ m _ u eq i,
    mul_le_mul_of_nonneg_right cfg.high (dist_nonneg (x:=Y e) (y:=Y z))]

theorem later (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : i < j) :
    G*assigned T w i e ≤ assigned T w j z := by
  have v := mul_le_mul_of_nonneg_right cfg.more (p.positive _ m i).le
  have a := mul_le_mul_of_nonneg_left (p.ring _ m i false).size (zero_le_one.trans cfg.big)
  linarith only [a,v,p.later _ _ m _ u eq _ _ lt,small p cfg f u j]

theorem pinned : Pinned T V E L w Y G :=
  ⟨p.toSeen,fun _ m => start p cfg f m,p.base,fun _ m => near p cfg f m,
    fun _ _ m _ u eq => close p cfg f m u eq,fun _ _ m _ u eq _ _ => later p cfg f m u eq,
    fun _ m => stays p cfg f m⟩

end
end Voronoi.PathMoves
