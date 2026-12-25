import Voronoi.ForwardFeet.Cone

/-!
# Comparisons from either endpoint of the core chord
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

open PlaneCopies (contact)

theorem read (unit : ‖N‖ = 1) (X Y : R3) :
    inner ℝ X N - inner ℝ Y N ≤ ‖X-Y‖ := by
  rw [← inner_sub_left]
  simpa only [unit,mul_one] using real_inner_le_norm (X-Y) N

theorem upper (q : Valid T V E L K) (g : Scale c η) (p : Short T E η)
    (m : e ∈ E) (i : Fin n) (a o : Bool) (unit : ‖N‖ = 1) :
    inner ℝ (contact T i e o) N - inner ℝ (T.Q e a) N ≤ 10*T.t e i false := by
  have v := (read unit (contact T i e o) (T.Q e o)).trans (feet q m i o)
  have w := (read unit (T.Q e o) (T.Q e a)).trans ((core_dist T e o a).trans (p e m i))
  linarith only [v,w,mul_le_mul_of_nonneg_right g.small (q.pos e m i false).le]

theorem lower (p : Short T E η) (m : e ∈ E) (i : Fin n) (a o : Bool)
    (unit : ‖N‖ = 1) (w : Advance T E η N) :
    29*η*T.t e i false ≤ inner ℝ (contact T i e o) N - inner ℝ (T.Q e a) N := by
  have v := (read unit (T.Q e a) (T.Q e o)).trans ((core_dist T e a o).trans (p e m i))
  have b : 30*η*T.t e i false ≤ inner ℝ (contact T i e o - T.Q e o) N := w e m i o
  rw [inner_sub_left] at b
  linarith only [v,b]

end
end Voronoi.ForwardFeet
