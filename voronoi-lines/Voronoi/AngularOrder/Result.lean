import Voronoi.Exposure.Standard
import Voronoi.AngularOrder.Tests

/-!
# The triple estimate with and without auxiliary tests
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}
variable {B₀ : g.Cell}
variable {d₀ : Finset S.label → ℝ} {F₀ : Finset (S.label × S.label)}

/-- First count a disjoint selection of balls if needed. Then
look up the direction of each remaining short pair at a leaf. -/
theorem valid (u : Test p) (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Partner.Target p) (Agreement.Bound depth₀) := by
  obtain ⟨d,a,b⟩ := budget u pz
  refine ⟨d,a,?_⟩
  rintro h n l S f κ k O I big rfl z t
  have y := b _ _ l
  refine .inr ⟨R3,inferInstance,normalAt f,radius u f big,?_,lookup y z⟩
  rcases t with ⟨rfl,w⟩|⟨rfl,c,w⟩
  · exact .inr (disjoint y z w)
  exact centers u z.mem c w y.positive

/-- All of the constants above may be fixed in advance. -/
theorem triples_at (χ : Option ℕ) (depth₀ : ℕ) :
    Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) := by
  obtain ⟨P,pz⟩ := Interleave.angles χ
  obtain ⟨V,pv⟩ := Interleave.motion χ depth₀
  obtain ⟨g⟩ := Departure.gauge
  obtain ⟨t⟩ := Departure.net g
  obtain ⟨p,rfl,⟨u⟩⟩ := AngularTest.choose P g t
  exact Partner.result V pv (pz _) (valid u (pz _))

theorem triples (χ : Option ℕ) : Guard.Bound (χ:=χ) Needle.Three :=
  (triples_at χ 1).classical_once

theorem skew : Shadow.SkewEstimate := Needle.skew (triples none)

end
end Voronoi.AngularOrder
