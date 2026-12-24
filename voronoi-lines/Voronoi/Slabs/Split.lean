import Voronoi.Slabs.Rank

/-!
# The data available for the first middle-range graph test
-/

namespace Voronoi.Slabs

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Voyage
variable {name : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}

structure Rows (s : Scene f) (I : Finset (Finset S.label)) (b : Frame R3)
    (ε : ℝ) (K₀ n m h : ℕ) (name : Finset S.label → ℕ) (S₀ : Finset S.label → ℝ) :
    Prop extends Notches.Family s I b ε K₀ n m where
  chosen : Notches.Chosen f I
  size : Size f I name S₀
  separate : Spaced I f.R.short name (basic f) ((10:ℝ)^(h+1))
  paid : units I f.R.short name ≤ K₀

theorem split (c : Notches.Family s I b ε K₀ n m) (a : Notches.Chosen f I) (h : ℕ) :
    Sight.Select I (loss h) (fun J => ∃ name S₀, Rows s J b ε K₀ n m h name S₀) := by
  obtain ⟨q,v,w⟩ := c.file (by decide)
  obtain ⟨k,y,t⟩ := names c.mem (fun _ z => Voyage.cheap c.toClock z) v
  apply (y.separate h).map
  intro J j _ g
  obtain ⟨S₀,r⟩ := (y.subset j).scale
  exact ⟨k,S₀,c.sub j,a.sub j,r,g,(units_sub j _ _).trans (t.trans w)⟩

end
end Voronoi.Slabs
