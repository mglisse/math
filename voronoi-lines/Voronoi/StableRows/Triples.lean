import Voronoi.StableRows.Cases

/-!
# A single exponential for arbitrary samples of triples with a fixed degeneracy bound
-/

namespace Voronoi.StableRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {n k₀ m : ℕ} {ε : ℝ}
variable {I J₁ : Finset (Finset S.label)}
open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {f : Model S p} {g : Canopy.Net R3} {s : Scene f}
open Dial Batch Propagation Pointer Iris Pupil
variable {b : Frame R3} {h L₀ K₀ : ℕ} {u : ℕ → ℕ}
variable {q : Finset S.label → R3} {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {key : Finset S.label → Inset.Key s}
variable {t : Finset S.label → Tag g}

theorem triples (d : ℕ) :
    Guard.Bound (χ:=some d) Needle.Three (Tier.Rate .height 1) := by
  obtain ⟨δ,H,G,w,v⟩ := StationRows.setup
  obtain ⟨b,k,cfg⟩ := v d
  obtain ⟨P,_⟩ := Current.angles_for .height (some d)
  obtain ⟨p,_,pc,t⟩ := TripleLists.prepare P w
  exact TripleLists.last cfg pc (zones cfg pc t)

end
end Voronoi.StableRows
