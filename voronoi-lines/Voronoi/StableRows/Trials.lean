import Voronoi.NormalLists.Ready
import Voronoi.AngleRows.Cost
import Voronoi.TapeRows.Record

/-!
# Preparing both lists for the stable interval estimate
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

theorem first (g₀ : Brace.Tools p) (space : Brace.Space m) (z : Aperture.Excludes χ k₀)
    (c : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (x : Chosen f I) (r : Grid f I q g m) (l : Iris.Rows s I g key t a K₀ L₀) :
    TapeRows.First s I (2*L₀) (AngleRows.rounds χ k₀) (AngleRows.price χ k₀) := by
  obtain ⟨U,rep,w,pay⟩ := Merger.merge l
  have d := w.team c y r l.long
  exact ⟨_,Pupil.plan s I rep a,d.long.paid pay le_rfl,d.once x,AngleRows.joint g₀ space z d x w⟩

theorem second (g₀ : Brace.Tools p) (space : Brace.Space m) (k₀ : ℕ)
    (c : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (x : Keys f I J₁ rep) (z : Grid f I (pole f false ∘ rep) g m)
    (l : Long s I g a L₀) :
    TapeRows.Second s I (2*L₀ + J₁.card) (AngleRows.rounds χ k₀) (AngleRows.price χ k₀) := by
  have d := Pupil.team c y x z l
  exact ⟨_,Pupil.plan s I rep a,d.long.paid (x.paid.trans (Nat.le_add_left ..)) (Nat.le_add_right ..),
    x.knownPlan s a,d.ready x,TripodRows.test g₀.toTools space.toSpace
      (le_max_right ..) (le_max_right ..) d⟩

end
end Voronoi.StableRows
