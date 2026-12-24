import Voronoi.Beam.Positions
import Voronoi.Compass.WideTest

/-!
# A common allowance decoded from a coarse cell
-/

namespace Voronoi.Sentry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Beam

/-- The level grid fixes a narrow bin for the aspect. -/
def key (f : Model S p) (i : Finset S.label) := Ticks.base (f.q i) (Ticks.index (f.q i))

def cap (s : Scene f) (i : Finset S.label) := s.W i + (992*key f i)/1000

def fee (s : Scene f) (i : Finset S.label) := Ticks.pow16 (cap s i)

def slack (f : Model S p) (i : Finset S.label) := Ticks.pow16 (key f i/10000)

theorem decode (mi : i ∈ S.M) (mj : j ∈ S.M) (a : s.coarse i = s.coarse j) :
    key f i = key f j := by
  have v := s.chart.matching mi mj (s.same mi mj a)
  unfold key Ticks.base
  rw [s.chart.bins i mi j mj,v]

theorem same_fee (mi : i ∈ S.M) (mj : j ∈ S.M) (a : s.coarse i = s.coarse j) :
    fee s i = fee s j := by
  unfold fee cap
  rw [s.same mi mj a,decode mi mj a]

theorem approx (f : Model S p) (mi : i ∈ S.M) :
    key f i ≤ f.q i ∧ 1000000*f.q i ≤ 1000001*key f i ∧ 10^10 ≤ key f i := by
  have := (f.index mi).approx
  have := f.enough mi
  unfold key
  norm_num
  omega

theorem freedom (f : Model S p) (mi : i ∈ S.M) : 1 ≤ slack f i :=
  Ticks.one.symm.le.trans (Ticks.grow (by have := approx f mi; norm_num at this; omega))

theorem room (s : Scene f) (mi : i ∈ S.M) : 10^25*(slack f i*fee s i) ≤ f.t i := by
  have h : (10:ℝ)^25 ≤ Ticks.pow16 25 := by norm_num [Ticks.pow16]
  unfold slack fee
  rw [←Ticks.add]
  apply (mul_le_mul_of_nonneg_right h (Ticks.pos _).le).trans
  rw [←Ticks.add]
  apply Ticks.above (f.pt mi)
  have := approx f mi
  have v := f.w mi s.offset
  have := f.raised mi
  have := f.enough mi
  unfold cap Scene.W
  unfold Model.diam at v
  omega

end
end Voronoi.Sentry
