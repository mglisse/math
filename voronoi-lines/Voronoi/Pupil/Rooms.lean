import Voronoi.Pupil.Data

/-!
# Agreement in an angular component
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

theorem linked (e : Bool) : Linked f g ((plan s I r a).board.near e) :=
  c.long.linked c.along e

theorem stay (v : Voyage.Room (plan s I r a) e x₀ y₀) :
    cube g f x₀.val ≤ cube g f y₀.val :=
  Iris.stay (x₀:=x₀) (y₀:=y₀) (c.linked e) v

theorem record (v : Voyage.Room (plan s I r a) e x₀ y₀) :
    theta f y₀.val ≤ 16 * theta f x₀.val ∧
    delta f false x₀.val y₀.val ≤ 10^40 * theta f x₀.val :=
  c.grid.record (x₀:=x₀) (y₀:=y₀) (c.linked e) v

theorem chain (mi : i ∈ I) (mj : j ∈ I) {o : Suffix.Role}
    (w : (plan s I r a).name o i = (plan s I r a).name o j) :
    ∃ U : g.Cell, cube g f i ≤ U ∧ cube g f j ≤ U := by
  cases o with
  | none => exact c.along mi mj (short.mp w).1 (short.mp w).2
  | some l => exact c.long.chain mi mj w

theorem descend (mi : i ∈ I) (mj : j ∈ I) {o : Suffix.Role}
    (w : (plan s I r a).name o i = (plan s I r a).name o j)
    (v : time I f i ≤ time I f j) : cube g f i ≤ cube g f j := by
  obtain ⟨_,u,y⟩ := c.chain mi mj w
  exact below_at mi mj u y v

theorem equal (mi : i ∈ I) (mj : j ∈ I) {o : Suffix.Role}
    (w : (plan s I r a).name o i = (plan s I r a).name o j)
    (v : time I f i = time I f j) : cube g f i = cube g f j :=
  le_antisymm (c.descend mi mj w v.le) (c.descend mj mi w.symm v.ge)

end Team

end
end Voronoi.Pupil
