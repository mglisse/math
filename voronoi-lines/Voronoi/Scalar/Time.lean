import Voronoi.Scalar.Ticks

/-!
# Each time works at both short roles
-/

namespace Voronoi.Scalar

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
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

def ordinate (f : Model S p) (b : Frame R3) (i : Finset S.label) :=
  Steering.coord b (pole f false i)

def stamp (f : Model S p) (zone : Zone) (b : Frame R3) (i : Finset S.label) :=
  left (width f zone i) (ordinate f b i)

def color (f : Model S p) (zone : Zone) (b : Frame R3) (i : Finset S.label) :=
  paint (width f zone i) (ordinate f b i)

theorem buffer (f : Model S p) (h : zone ≠ .stable) (b : Frame R3)
    (mi : i ∈ S.M) (e) :
    10000 * width f zone i ≤ Steering.coord b (pole f e i) - stamp f zone b i ∧
    Steering.coord b (pole f e i) - stamp f zone b i ≤ 10^6 * width f zone i := by
  apply padded (width_pos f mi _)
  exact (Steering.step_le b (pole f e i) (pole f false i)).trans
    ((dist_eq_norm ..).symm.le.trans (exchange f h mi e))

theorem placed (f : Model S p) (h : zone ≠ .stable) (b : Frame R3)
    (mi : i ∈ S.M) : Placed f zone b i (stamp f zone b i) := by
  intro e
  have a := buffer f h b mi e
  exact ⟨by linarith only [a.1,width_pos f mi zone],a.2⟩

end
end Voronoi.Scalar
