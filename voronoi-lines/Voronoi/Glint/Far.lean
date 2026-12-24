import Voronoi.Glint.Color

/-!
# A list of separated normals on one long pair needs separated positions
-/

namespace Voronoi.Glint

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon

theorem distant (mi : i ∈ S.M) (mj : j ∈ S.M)
    (l : color s e i = color s e j) (b : f.R.long e i = f.R.long e j) (a : Apart f i j) :
    8 * max (S.d i) (S.d j) < dist (f.pos i) (f.pos j) := by
  by_contra! deny
  have x : f.R.atEnd e j = f.R.atEnd e i := (Prod.mk.inj b.symm).1
  have y : f.R.z j = f.R.z i := (Prod.mk.inj b.symm).2
  have u := role f mi e
  have v : f.R.atEnd e i ∈ j := x ▸ role f mj e
  have t := shadow s mi mj rfl x u v a
  have w := shadow s mj mi x rfl v u (swap a)
  have n := same l
  unfold narrow Pointer.site at n
  rw [x,y] at n
  rw [y] at w
  apply t.remote w n
  change ‖S.Q j (f.R.atEnd e i)-S.Q i (f.R.atEnd e i)‖ ≤ _
  rw [← dist_eq_norm,dist_comm]
  linarith only [Ramp.shift f mi mj u v,deny,le_max_left (S.d i) (S.d j),
    le_max_right (S.d i) (S.d j)]

end
end Voronoi.Glint
