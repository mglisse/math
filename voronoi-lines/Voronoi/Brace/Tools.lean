import Voronoi.Clip.Count
import Voronoi.Tripod.Picks
import Voronoi.Reeds.Counts

/-!
# Choosing space for the common short graph test
-/

namespace Voronoi.Brace

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}

def factor := 10^100*Tripod.factor

structure Tools (p : Plot.Parameters χ) : Prop extends Tripod.Tools p where
  extra : Rings.Cap p factor

theorem af : accuracy*factor = 10^100*(10^110) := by
  rw [factor,mul_left_comm,Tripod.af]

theorem prepare (P : Angles χ) :
    ∃ p : Plot.Parameters χ, p.angles = P ∧ Tools p := by
  obtain ⟨p,h,_,_,l,v⟩ := Tripod.prepare P 1 (1000*(Ticks.tick factor+1))
  refine ⟨p,h,v,?_,(Ticks.upper _).le.trans (Ticks.grow (by omega))⟩
  exact mul_pos (by norm_num) v.space.positive

structure Space (m : ℕ) : Prop extends Tripod.Space m where
  extra : 10^70*Vane.rate ≤ Iris.ratio m

theorem enough (d : ℕ) : ∃ m ≥ d, Space m := by
  obtain ⟨m,l,y⟩ := Tripod.enough (max d (Ticks.tick (10^70*Vane.rate)+1).toNat)
  refine ⟨m,le_trans (le_max_left ..) l,y,?_⟩
  exact (Ticks.upper _).le.trans (Ticks.grow (by omega))

end
end Voronoi.Brace
