import Voronoi.PlaneCopies.Statement
import Voronoi.ContactOrder.Support

/-!
# Large displacements of the feet on a short chord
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

/-- The tolerance η controls both the chord and the error in the direction.
The angular test has threshold c. -/
structure Scale (c η : ℝ) : Prop where
  pos : 0 < c
  half : c ≤ 1/2
  step : 0 < η
  tiny : 100*η ≤ c^2

theorem Scale.le (g : Scale c η) : η ≤ c := by
  nlinarith only [g.tiny,g.step,mul_nonneg g.pos.le (show 0 ≤ 1-c by linarith only [g.half])]

theorem Scale.small (g : Scale c η) : η ≤ 1 := g.le.trans (by linarith only [g.half])

theorem Scale.gap (g : Scale c η) (h : 1 ≤ η*K) : 8 ≤ c*K := by
  have t : 8*η ≤ c := by
    nlinarith only [g.tiny,g.step,mul_nonneg g.pos.le (show 0 ≤ 1-c by linarith only [g.half])]
  have p := pos_of_mul_pos_right (zero_lt_one.trans_le h) g.step.le
  linarith only [h,mul_le_mul_of_nonneg_right t p.le]

def Short (T : Table S Z n) (E : Finset Z) (η : ℝ) :=
  ∀ e ∈ E, ∀ i, T.D e ≤ η*T.t e i false

def Large (T : Table S Z n) (c : ℝ) (e : Z) (i : Fin n) :=
  ∃ a, c*T.t e i false ≤ ‖T.U e i a‖

def Advance (T : Table S Z n) (E : Finset Z) (η : ℝ) (N : R3) :=
  ∀ e ∈ E, ∀ i a, 30*η*T.t e i false ≤ inner ℝ (T.U e i a) N

theorem Short.sub (p : Short T E η) (s : H ⊆ E) : Short T H η :=
  fun _ m => p _ (s m)

theorem Short.pick (p : Short T E η) (t : Fin b ↪o Fin n) : Short (T.pick t) E η :=
  fun _ m i => p _ m (t i)

end
end Voronoi.ForwardFeet
