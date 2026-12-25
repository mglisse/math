import Voronoi.ForwardFeet.Power

/-!
# One projected motion works at both feet
-/

namespace Voronoi.ForwardFeet

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

variable (q : Valid T V E L K)
include q

theorem projected (m : e ∈ E) (i : Fin n) (a o : Bool) :
    ‖T.U e i o‖^2 - 27*T.t e i false*T.D e ≤ inner ℝ (T.U e i a) (T.M e i false) := by
  have v := (real_inner_le_norm (T.U e i a) (T.M e i a-T.M e i false)).trans
    (mul_le_mul (feet q m i a) (motions q m i a) (norm_nonneg _)
      (mul_nonneg (by norm_num) (q.pos _ m _ _).le))
  rw [inner_sub_right,projection q m] at v
  linarith only [v,cost q m i a o]

theorem speed (g : Scale c η) (p : Short T E η) (m : e ∈ E)
    (w : Large T c e i) (a : Bool) :
    73*η*T.t e i false ≤ inner ℝ (T.U e i a) (T.R e i false) := by
  obtain ⟨o,y⟩ := w
  have h := q.pos e m i false
  have x := mul_le_mul_of_nonneg_right g.tiny (sq_nonneg (T.t e i false))
  have v := pow_le_pow_left₀ (mul_nonneg g.pos.le h.le) y 2
  have z := mul_le_mul_of_nonneg_left (p e m i) h.le
  have u := projected q m i a o
  have k : T.M e i false = T.t e i false • T.R e i false := Frame.dir_eq h
  rw [k,real_inner_smul_right] at u
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [x,v,z,u]

end
end Voronoi.ForwardFeet
