import Voronoi.PathMoves.Upper

/-!
# Reading assigned lengths in a group of close returns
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

def Fixed (T : Table S Z n) (Y : Z → R3) (r : Fin n → Z → ℝ) (G : ℝ) (e : Z) :=
  ∀ i, ∃ a : Bool, ∀ j, 4*G*‖contact T i e a-Y e‖ ≤ r j e

variable (p : NodeRows.Bound T V E L w Y r C K) (cfg : Gap C G ε K)
variable (f : ∀ e ∈ E, Fixed T Y r G e)
include p cfg f

theorem small (m : e ∈ E) (i : Fin n) : r i e ≤ 4*assigned T w i e := by
  obtain ⟨a,u⟩ := f e m i
  exact low p cfg m (u i)

theorem stays (m : e ∈ E) (i : Fin n) :
    ∃ a, ∀ j, G*‖contact T i e a-Y e‖ ≤ assigned T w j e := by
  obtain ⟨a,u⟩ := f e m i
  exact ⟨a,fun j => by linarith only [u j,small p cfg f m j]⟩

theorem near (m : e ∈ E) (i : Fin n) (a : Bool) :
    ‖contact T i e a-Y e‖ ≤ 7*assigned T w i e := by
  rw [← dist_eq_norm]
  linarith only [small p cfg f m i,(p.ring _ m i a).hi]

theorem start (m : e ∈ E) (i : Fin n) : 4*G*initial T w e ≤ assigned T w i e := by
  have v := p.base _ m
  have q : 0 ≤ initial T w e := by linarith only [dist_nonneg.trans v]
  have z := mul_le_mul_of_nonneg_right cfg.start q
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le cfg.large)
  linarith only [z,p.size _ m i,mul_le_mul_of_nonneg_left (small p cfg f m i)
    (zero_le_one.trans cfg.large)]

end
end Voronoi.PathMoves
