import Voronoi.Batch.Leaves
import Voronoi.Steering.End
import Voronoi.Watch.Sample

/-!
# Turning a short role of an original mark into a tangent sphere
-/

namespace Voronoi.Pointer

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

def site (f : Model S p) (e : Bool) (i : Finset S.label) := S.L (f.R.atEnd e i)
def ball (f : Model S p) (e : Bool) (mi : i ∈ S.M) : Voronoi.Watch.Sphere (site f e i) :=
  Voronoi.Watch.atMark mi (role f mi e)

def angle (f : Model S p) (i : Finset S.label) := f.len i/S.r i
def normed (f : Model S p) (i : Finset S.label) := f.H i/S.r i
def theta (f : Model S p) (i : Finset S.label) := f.t i/S.r i
def reading (f : Model S p) (e : Bool) (i : Finset S.label) :=
  Voronoi.Watch.read (pole f e i) (site f (!e) i)

theorem cap (f : Model S p) (mi : i ∈ S.M) (e : Bool) (c : Stations.Caps S b) :
    Steering.Cap b (ball f e mi) :=
  ⟨c.direction _ mi _ (role f mi e),c.near _ mi _ (role f mi e)⟩

theorem partner (f : Model S p) (i : Finset S.label) (e : Bool) :
    Steering.gap (site f e i) (site f (!e) i) = f.sigma i := by
  cases e
  · exact norm_sub_rev _ _
  rfl

theorem gap (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    (ball f e mi).len (site f (!e) i) = f.len i := by
  refine (Voronoi.Watch.at_length mi (role f mi e) (f.R.atEnd (!e) i)).trans ?_
  rw [dist_comm,dist_eq_norm]
  cases e
  · rfl
  exact norm_sub_rev _ _

theorem offset (S : Sample R3 χ) (i) (x y : S.label) :
    ‖Voronoi.Watch.perp (S.L y) (S.Q i x)‖ = ‖ShortPairs.side S i y x‖ :=
  norm_sub_rev _ _

end
end Voronoi.Pointer
