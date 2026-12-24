import Voronoi.Voyage.Cross

/-!
# Long rows and small keys in the original spatial tree
-/

namespace Voronoi.Voyage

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
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

theorem offset (s : Scene f) (mi : i ∈ S.M) (e) :
    dist (f.pos i) (point f e i) ≤ 100 * (s.coarse i).radius := by
  rw [dist_comm]
  linarith only [Dial.difference f e i,Dial.short f mi,s.scale mi,(s.coarse i).pos]

theorem coarse (mi : i ∈ S.M) (mj : j ∈ S.M) (a : s.coarse i = s.coarse j)
    (e) : Link s.net f.pos (point f e) i j (s.coarse j).radius := by
  refine ⟨by rw [←a]; exact offset s mi e,offset s mj e,s.coarse j,le_rfl,?_,s.contains ..⟩
  rw [←a]
  exact s.contains ..

theorem low (mi : i ∈ S.M) (x : Uses f .low i) : f.H i ≤ f.t i :=
  x.1.trans ((Bend.sooner f mi (by decide : (950:ℤ) ≤ 1000)).trans (Bend.pressure f mi))

theorem key (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (x : Uses f .low i) (y : Uses f .low j) (e) :
    Link s.net f.pos (point f e) i j (max (s.coarse i).radius (s.coarse j).radius) := by
  refine Link.of_nodes (z:=s.ref (f.R.short i))
    ((offset s mi e).trans (by gcongr; exact le_max_left ..))
    ((offset s mj e).trans (by gcongr; exact le_max_right ..))
    (A:=s.coarse i) (D:=s.coarse j) (s.contains ..) (s.contains ..)
    (le_max_left ..) (le_max_right ..) (s.pin mi (low mi x)) ?_
  rw [a]
  exact s.pin mj (low mj y)

end
end Voronoi.Voyage
