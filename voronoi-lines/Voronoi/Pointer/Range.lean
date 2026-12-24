import Voronoi.Pointer.Window

/-!
# Testing a later observation on a shared line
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

def later (f : Model S p) (e : Bool) (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) :
    Voronoi.Watch.Sphere (site f e i) :=
  Voronoi.Watch.atMark mj (h.symm ▸ role f mj e)

theorem later_pole (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) :
    (later f e mj h).n = pole f e j := congrArg (normal S j) h

theorem later_q (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) :
    (later f e mj h).q = point f e j := congrArg (S.Q j) h

theorem later_safe (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) :
    (later f e mj h).Safe (site f (!e) i) :=
  Voronoi.Watch.at_safe mj (h.symm ▸ role f mj e) _

theorem later_cap (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j)
    (x : Stations.Caps S b) : Steering.Cap b (later f e mj h) :=
  ⟨x.direction _ mj _ (h.symm ▸ role f mj e),x.near _ mj _ (h.symm ▸ role f mj e)⟩

theorem later_turn (mi : i ∈ S.M) (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) :
    Steering.turn (ball f e mi) (later f e mj h) = delta f e i j := by
  rw [Steering.turn,later_pole,norm_sub_rev]
  rfl

theorem sharper (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    4 * Steering.gap (site f e i) (site f (!e) i) ≤ 1 := by
  rw [partner]
  linarith only [(scale f mi e).small,f.ps mi]

end
end Voronoi.Pointer
