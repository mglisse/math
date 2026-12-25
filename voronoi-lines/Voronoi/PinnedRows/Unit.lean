import Voronoi.PinnedRows.Data

/-!
# Angular scales and actual lengths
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

namespace Fan
variable (p : Fan T V E L Y K G)
include p

theorem unit (m : e ∈ E) (i) : ‖normalAt T i e‖ = 1 :=
  norm_normal (p.outer _ m i).mem (p.outer _ m i).left

theorem radius (m : e ∈ E) (i) : 0 < S.r (T.X i e) :=
  S.positive_r _ (p.outer _ m i).mem

theorem diam (m : e ∈ E) (i) : 0 < S.d (T.X i e) :=
  S.positive_d _ (p.outer _ m i).mem

theorem slope_r (m : e ∈ E) (i) : slope T i e * S.r (T.X i e) = S.d (T.X i e) :=
  div_mul_cancel₀ _ (p.radius m i).ne'

theorem thin (m : e ∈ E) (i) : G*slope T i e ≤ 1 := by
  rw [slope,← mul_div_assoc,div_le_iff₀ (p.radius m i),one_mul]
  exact p.tall _ (p.outer _ m i).mem

theorem small (m : e ∈ E) (i j) : ‖contact T i e false-Y e‖ ≤ S.d (T.X j e) :=
  (le_mul_of_one_le_left (norm_nonneg _) p.large).trans (p.pin _ m i j)

theorem grow (m : e ∈ E) (s : z ∈ E) (eq : V a e = V a z) (lt : i < j) :
    S.d (T.X i e) ≤ S.d (T.X j z) :=
  (le_mul_of_one_le_left (p.diam m i).le p.large).trans (p.later _ _ m _ s eq _ _ lt)

theorem fall (m : e ∈ E) (s : z ∈ E) (eq : V a e = V a z) (lt : i < j) :
    slope T j z ≤ slope T i e :=
  (le_mul_of_one_le_left (p.ring.pos _ s j).le p.large).trans (p.drop _ _ m _ s eq _ _ lt)

end Fan

end
end Voronoi.PinnedRows
