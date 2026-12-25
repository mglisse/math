import Voronoi.SlabWalk.Net

/-!
# A common number of steps for the two possible conclusions
-/

namespace Voronoi.SlabWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression ForwardFeet PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

open Tier

def need (d m k b h : ℕ) := (k+1)*(required d m h+b)+2

def fee (d m k b J h : ℕ) := 2^need d m k b h * (k+1) * (J+PlaneCopies.price d m h)

theorem required_rate (μ : Basis) (d m : ℕ) : Rate μ 0 (required d m) :=
  (count_rate μ _ _).mul ((distance_rate μ).add (.const 1))

theorem need_rate (μ : Basis) (d m k b : ℕ) : Rate μ 0 (need d m k b) :=
  ((Rate.const (k+1)).mul ((required_rate μ d m).add (.const b))).add (.const 2)

theorem fee_rate (μ : Basis) (d m k b J : ℕ) : Rate μ 1 (fee d m k b J) :=
  (((need_rate μ d m k b).exp 2).mul (.const (k+1))).mul
    ((Rate.const J).add (price_rate μ d m))

def Angular (d b J : ℕ) (c G : ℝ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
    {n L : ℕ} {K : ℝ} {T : Table S Z n}, b ≤ n → G ≤ K →
      Valid T V E L K → SmallFeet T E c → ThinAt V E (J*L)

theorem cheap (J L M : ℕ) : J*L ≤ (L+1)^2 * (J+M) := by
  rw [mul_comm J L]
  exact Nat.mul_le_mul (by nlinarith) (Nat.le_add_right ..)

end
end Voronoi.SlabWalk
