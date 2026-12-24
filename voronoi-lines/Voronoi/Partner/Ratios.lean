import Voronoi.Partner.Power

/-!
# Both radius ratios and the motion in units of one mark
-/

namespace Voronoi.Partner

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}
open Bend
variable {big : Bool}
open Rings

structure Pair (f : Model S p) (e : Bool) (i j : Finset S.label) : Prop where
  hit : Beam.Pair f e i j
  large : Big f i
  motion : dist (point f e j) (point f e i) ≤ factor f i * S.d i
  turn : S.r i * delta f e i j ≤ factor f i ^ 7 * S.d i
  high : S.r j ≤ factor f i * S.r i
  low : S.r i ≤ factor f i * S.r j

theorem pair (a : Rings.Near f true e K i j) (v : Place f I O) (mi : i ∈ I) (mj : j ∈ I)
    (u : Big f i) : Pair f e i j := by
  refine ⟨a.calm,u,(a.shift v mi mj).trans (short f a.mem),
    (a.small v mi mj).trans (lower f a.mem),?_,?_⟩
  · have := v.distance mi mj a.calm
    have := measure a.calm.symm
    have := f.enough a.mem
    apply (Ticks.upper _).le.trans
    refine (Ticks.grow (b:=f.q i / 10 - 100 + Ticks.tick (S.r i)) ?_).trans ?_
    · omega
    rw [Ticks.add]
    exact mul_le_mul_of_nonneg_left (Ticks.lower (S.positive_r _ a.mem)) (pos f i).le
  have := v.distance mj mi a.calm.symm
  have := v.aspect mi mj a.calm
  have := measure a.calm
  have := f.enough a.mem
  apply (Ticks.upper _).le.trans
  refine (Ticks.grow (b:=f.q i / 10 - 100 + Ticks.tick (S.r j)) ?_).trans ?_
  · omega
  rw [Ticks.add]
  exact mul_le_mul_of_nonneg_left (Ticks.lower (S.positive_r _ a.later)) (pos f i).le

end
end Voronoi.Partner
