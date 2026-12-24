import Voronoi.Partner.Bound
import Voronoi.CylinderTest.Signals
import Voronoi.Breadth.Feet

/-!
# Constants for the two angular tests
-/

namespace Voronoi.AngularTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}

structure Test (p : Plot.Parameters χ) where
  gauge : Departure.Gauge
  net : Departure.Net gauge
  cap : 4*p.c ≤ gauge.ε
  A : ℝ
  large : 10^10 ≤ A
  small : 100 ≤ A*p.c
  angle : 100*(p.angles.atQ 0).K ≤ A
  cylinder : 10000*gauge.K ≤ A
  room : 10^13*A ≤ Ticks.pow16 (p.depth/1000)

namespace Test
variable (u : Test p)

theorem pos : 0 < u.A := by linarith only [u.large]

theorem one : 1 ≤ u.A := by linarith only [u.large]

theorem space : 400 ≤ u.A*u.gauge.ε := by
  linarith only [mul_le_mul_of_nonneg_left u.cap u.pos.le,u.small]

theorem allows : Rings.Cap p (10^12*u.A+2) :=
  ⟨by linarith only [u.large],by linarith only [u.room,u.large]⟩

def rows := CylinderTest.lists (CylinderTest.windows u.net (CylinderTest.loss χ)) (p.angles.atQ 0).b

def rate (h : ℕ) := CylinderTest.charge u.net (CylinderTest.loss χ) (CylinderTest.windows u.net (CylinderTest.loss χ))
  (p.angles.atQ 0).b (p.angles.labels h)

theorem slow : Slow u.rate :=
  (Slow.const _).mul (p.angles.slow.add (Slow.const _))

theorem rows_pos : 1 ≤ u.rows := Nat.le_add_left _ _

end Test

end
end Voronoi.AngularTest
