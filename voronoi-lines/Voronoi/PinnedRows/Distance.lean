import Voronoi.PinnedRows.Scale

/-!
# Both contacts stay near the chosen origins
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

def Small (T : Table S Z n) (Y : Z → R3) (e : Z) (i : Fin n) (μ : ℝ) :=
  ‖contact T i e true-Y e‖ ≤ μ*S.d (T.X i e)

namespace Fan
variable (p : Fan T V E L Y K G)
include p

theorem both (m : e ∈ E) (s : Small T Y e i μ) (k₀ : 3 ≤ μ*G)
    (u : r = (T.l e).1 ∨ r = (T.l e).2) : ‖S.Q (T.X i e) r-Y e‖ ≤ μ*S.d (T.X i e) := by
  rcases u with rfl|rfl
  · have t := p.pin e m i i
    change ‖contact T i e false-Y e‖ ≤ μ*S.d (T.X i e)
    apply le_of_mul_le_mul_left _ p.pg
    linarith only [t,mul_le_mul_of_nonneg_right k₀ (p.diam m i).le,p.diam m i]
  exact s

theorem resolves (m : e ∈ E) (lt : i < l) (s : Small T Y e i μ)
    (k₀ : 3 ≤ μ*G) (tiny : 2*μ*K ≤ c)
    (b : G*‖O-Y e‖ ≤ 3*S.d (T.X i e)) :
    BoxAngles.Resolves S (T.X l e) (T.X i e) (T.l e).1 (T.l e).2 O c := by
  have pm := pos_of_mul_pos_left (by linarith only [k₀] : 0 < μ*G) p.pg.le
  intro r u
  have j := norm_sub_le_norm_sub_add_norm_sub (S.Q (T.X i e) r) (Y e) O
  rw [norm_sub_rev (Y e)] at j
  have h : ‖O-Y e‖ ≤ μ*S.d (T.X i e) := by
    refine le_of_mul_le_mul_left ?_ p.pg
    linarith only [b,mul_le_mul_of_nonneg_right k₀ (p.diam m i).le]
  change (S.r (T.X i e))⁻¹ * dist _ O ≤ c*turn T l i e
  rw [inv_mul_eq_div,div_le_iff₀ (p.radius m i),dist_eq_norm]
  linarith only [j,p.both m s k₀ u,h,mul_le_mul_of_nonneg_left (p.size m lt).1 pm.le,
    mul_le_mul_of_nonneg_right tiny (mul_pos (p.positive m lt) (p.radius m i)).le]

end Fan

end
end Voronoi.PinnedRows
