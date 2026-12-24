import Voronoi.Gain.Table

/-!
# Separated pressure rows for the graph test
-/

namespace Voronoi.Gain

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
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}
variable {a₃ : Fin n → Finset S.label}
variable {F₁ : Finset (S.label × S.label)}

/-- The selected indices leave room to accumulate pressure on
one edge and then change to any other edge in the table. -/
def pick (k : 10002*m ≤ n) (i : Fin m) : Fin n := ⟨10002*i.val,by omega⟩

theorem skip (k : 10002*m ≤ n) {i j : Fin m} (t : i < j) :
    (pick k i).val+10002 ≤ (pick k j).val := by
  unfold pick
  dsimp only
  omega

namespace Table
variable (b : Table s c₀ I name A₀ O T)
include b

theorem gap (l : r₀.val+10002 ≤ r₁.val) (x y : E₀)
    (tag : (∀ i, S.d (A₀ i x) ≤ T) ∨ ∀ i, T ≤ S.d (A₀ i x)) :
    Duo.Gap f T (A₀ r₀ x) (A₀ r₁ y) := by
  let k : Fin n := ⟨r₀.val+10001,by omega⟩
  have v : k < r₁ := Fin.lt_def.mpr (by unfold k; dsimp; omega)
  exact (b.path x).cross (r₀:=r₀) (r₁:=k) tag le_rfl (b.member ..)
    (b.ranges.strict c₀.large v x y).le

theorem uniform (k : 10002*(2*c₀.rows) ≤ n)
    (tag : ∀ a, (∀ i, S.d (A₀ i a) ≤ T) ∨ ∀ i, T ≤ S.d (A₀ i a)) :
    Timeline.Cheap E₀ (c₀.cost (levels S.n)) := by
  apply Duo.graph (s:=s) (O:=O) (T:=T) (A₁:=fun i => A₀ (pick k i)) _ c₀.test
  refine ⟨fun _ _ => b.located ..,fun _ _ => b.edge ..,fun _ _ h x y => b.gap (skip k h) x y (tag x),?_⟩
  intro i j h x
  exact b.advance (Fin.lt_def.mpr (by have := skip k h; omega)) x

end Table

end
end Voronoi.Gain
