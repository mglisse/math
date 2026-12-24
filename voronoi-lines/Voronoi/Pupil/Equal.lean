import Voronoi.Pupil.Rooms

/-!
# A long row and its time fix the band
-/

namespace Voronoi.Pupil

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
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}

namespace Team
variable (c : Team s I b ε n m L₀ g q r a)
include c

theorem same : (plan s I r a).Same := by
  intro e i mi j mj w t
  have v := c.equal mi mj w t
  obtain ⟨y,z,_⟩ := Pupil.long.mp w
  apply Encounter.aligned c.toData c.aim mi mj y z
  · linarith only [c.grid.fine mi mj v, tp f (c.mem mi)]
  · linarith only [c.grid.within mi mj (show time I f i ≤ time I f j from t.le),tp f (c.mem mi)]
  linarith only [c.grid.within mj mi (show time I f j ≤ time I f i from t.ge),tp f (c.mem mj)]

theorem spread (mi : i ∈ I) (mj : j ∈ I)
    (w : f.R.long e i = f.R.long e j) (z : s.coarse i = s.coarse j)
    (t : time I f i < time I f j) : 10^60 * theta f j < delta f e i j ∨
      theta f i < 10^10 * delta f e i j := by
  by_contra! h
  have x := Encounter.fixed c.toData c.aim mi mj w z h.2 h.1
  linarith only [x.2,c.grid.next mi mj t,tp f (c.mem mj)]

end Team

end
end Voronoi.Pupil
