import Voronoi.StableRows.Goal
import Voronoi.ScalarRows.Goal

/-!
# All three zones have one exponential overhead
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

open Tier

variable {d B J : ℕ} {p : Plot.Parameters (some d)} {H G δ : ℝ}

theorem stable (cfg : StationRows.Setup d B J H G δ) (pc : p.c ≤ δ)
    (g₀ : Brace.Tools p) (space : Brace.Space m) (g₁ : Aperture.Excludes (some d) k₀) :
    TripleLists.Covers p .stable := by
  intro v t
  obtain ⟨u,y,q⟩ := NormalLists.ready cfg pc m
  have a := (Rate.const 2).mul y
  have e := TapeRows.rate (AngleRows.rounds (some d) k₀)
    (Rate.const (AngleRows.price (some d) k₀)) t
  have l := (Rate.const 1).add (e.mul (.const (Iris.cost m)))
  exact ⟨_,(a.mul ((l.mul e).mul (.const (Iris.cost m)))).mul (.const 4),
    fun h => goal g₀ space g₁ q (v h) h⟩

theorem zones (cfg : StationRows.Setup d B J H G δ) (pc : p.c ≤ δ) (g₀ : Brace.Tools p) :
    GateLists.Enough p := by
  obtain ⟨m,_,space⟩ := Brace.enough 1
  obtain ⟨l,r⟩ := ScalarRows.covers g₀
  exact TripleLists.enough l r (stable cfg pc g₀ space (Wing.sufficient (Latch.last _)))

end
end Voronoi.StableRows
