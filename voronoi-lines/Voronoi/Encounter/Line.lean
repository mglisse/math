import Voronoi.Notches.Chosen

/-!
# Exact station distances at a common end
-/

namespace Voronoi.Encounter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}
open Voyage

theorem signed (h : f.R.atEnd e i = f.R.atEnd e j) :
    shift f e i j = Travel.step S i j (f.R.atEnd e i) := by
  rw [shift,Pointer.site,Dial.point,Dial.point,←h,Travel.step]
  simp only [Sample.Q,Site.foot,Site.station_at]

theorem length (h : f.R.atEnd e i = f.R.atEnd e j) :
    |shift f e i j| = dist (point f e j) (point f e i) := by
  rw [signed h,←Travel.length,dist_eq_norm,Dial.point,Dial.point,←h]

theorem add (h : f.R.atEnd e i = f.R.atEnd e j) :
    shift f e i k = shift f e i j + shift f e j k := by
  have t := congrArg S.L h
  change site f e i = site f e j at t
  unfold shift
  rw [t]
  ring

def Short (f : Model S p) (e : Bool) (i j : Finset S.label) (ε : ℝ) :=
  1000 * (ε * shift f e i j) ≤ S.d i

theorem short (mi : i ∈ S.M) (w : Pointer.Test f e mi j K ε False D)
    (u : 10^100*allowance f i K ≤ S.d i)
    (r : S.d i + dist (point f e j) (point f e i) ≤ D) :
    Short f e i j ε := by
  have y := Voyage.single mi w (by linarith only [u,r,S.positive_d _ mi])
  unfold Short
  linarith only [u,y.1,S.positive_d _ mi]

end
end Voronoi.Encounter
