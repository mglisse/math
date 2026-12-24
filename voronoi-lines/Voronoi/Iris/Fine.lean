import Voronoi.Iris.Cubes

/-!
# Fine angular colors separate uses in a cube
-/

namespace Voronoi.Iris

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}

namespace Grid
variable (c : Grid f I q g m)
include c

theorem near (a : i ∈ I) (b : j ∈ I) (u : cube g f i ≤ leaf g f j) :
    delta f false i j ≤ 4 * size f i := by
  rw [←c.radius a,delta,←dist_eq_norm]
  exact g.inside (contains ..) (c.cells.mem _ a) u (c.cells.mem _ b)

theorem close (a : i ∈ I) (b : j ∈ I) (u : cube g f i ≤ leaf g f j) :
    delta f false i j ≤ 10^40 * theta f i := by
  linarith only [c.near a b u,(sizes f (c.mem a)).2.1,tp f (c.mem a)]

theorem ident (a : i ∈ I) (b : j ∈ I) (u : cube g f i = cube g f j) :
    level f i = level f j := by
  have t := congrArg Node.radius u
  rw [c.radius a,c.radius b] at t
  exact add_right_cancel (Ticks.strict.injective t)

theorem fine (a : i ∈ I) (b : j ∈ I) (u : cube g f i = cube g f j) :
    10^37 * delta f false i j ≤ theta f i := by
  have v := c.ident a b u
  have y : low f i = low f j := by rw [low,low,v]
  have z : g.cell (pole f false i) (low f i) = g.cell (pole f false j) (low f j) := by
    by_contra x
    have d := c.apart _ a _ b y x
    have h := c.close a b (u.le.trans (contains ..))
    rw [dist_eq_norm] at d
    change (10^90-4)*small f i < delta f false i j at d
    linarith only [d,h,(sizes f (c.mem a)).2.2.1,tp f (c.mem a)]
  have l := g.inside (g.contains _ (low f i)) (c.cells.mem _ a)
    (z.le.trans (g.contains _ _)) (c.cells.mem _ b)
  rw [g.level (c.below a),dist_eq_norm] at l
  change delta f false i j ≤ 4*small f i at l
  linarith only [l,(sizes f (c.mem a)).2.2.2,tp f (c.mem a)]

end Grid

end
end Voronoi.Iris
