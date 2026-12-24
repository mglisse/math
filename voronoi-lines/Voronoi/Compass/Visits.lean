import Voronoi.Compass.Settings

/-!
# Three visits on a branch suffice for a graph test
-/

namespace Voronoi.Compass

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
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
open Duo
variable {q₀ t₀ r₂ : Finset S.label → s.Cell}
variable {step : Finset S.label → Finset S.label → Prop}
variable {h : ℕ}

/-- Only the last condition depends on the type of short request.
The smaller cell contains the other record. -/
structure Next {s : Scene f} (q₀ : Finset S.label → s.Cell) (step : Finset S.label → Finset S.label → Prop)
    (i j : Finset S.label) : Prop where
  pair : f.R.short i = f.R.short j
  high : q₀ j < q₀ i
  low : q₀ i ≤ s.bottom j
  add : step i j

structure AtLeast (s : Scene f) (A : ℝ) (i j : Finset S.label) : Prop where
  turn : ∀ e, Turn s e i j
  last : ∀ e, A ≤ 10^12*(S.r j*delta f e i j)

/-- Two comparisons on the same pair. In the first line the third
visit may be needed to prove that a turn occurs. In the second it
provides a size large enough to change edges. -/
structure Test {s : Scene f} (I : Finset (Finset S.label)) (q₀ : Finset S.label → s.Cell)
    (step : Finset S.label → Finset S.label → Prop) : Prop where
  sub : I ⊆ S.M
  time : ∀ i ∈ I, (q₀ i).radius ≤ f.t i
  advance : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ ⦃k⦄, k ∈ I →
    Next (s:=s) q₀ step i j → Next (s:=s) q₀ step j k →
    q₀ i ≤ s.bottom k → AtLeast s (q₀ i).radius i j
  cross : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ ⦃k⦄, k ∈ I →
    Next (s:=s) q₀ step i j → Next (s:=s) q₀ step j k →
    10^20 * Dial.cost f i (max (S.d i) (q₀ i).radius) ≤ (q₀ k).radius

def contact (f : Model S p) (i : Finset S.label) (e : Bool) := point f e i

variable {c₀ : Settings p}
structure Visits (s : Scene f) (c₀ : Settings p)
    (q₀ : Finset S.label → s.Cell) (step : Finset S.label → Finset S.label → Prop)
    (I : Finset (Finset S.label)) (A₀ : Fin n → E₀ → Finset S.label)
    (O : R3) (T : ℝ) : Prop where
  test : Test (s:=s) I q₀ step
  mem : ∀ i a, A₀ i a ∈ I
  edge : ∀ i a, f.R.short (A₀ i a) = a.val
  ranges : Horizon.Ranges q₀ (contact f) A₀ O T c₀.R
  follow : ∀ ⦃i j⦄, i < j → ∀ a, Next (s:=s) q₀ step (A₀ i a) (A₀ j a)

end
end Voronoi.Compass
