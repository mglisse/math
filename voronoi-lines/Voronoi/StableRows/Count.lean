import Voronoi.StableRows.Trials

/-!
# Counting the representative subset and then the whole set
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

def expense (χ : Option ℕ) (k h n m : ℕ) :=
  let C := TapeRows.price (AngleRows.rounds χ k) h (AngleRows.price χ k) n
  (1 + C * Iris.cost m) * C * Iris.cost m

theorem count (g₀ : Brace.Tools p) (space : Brace.Space m) (g₁ : Aperture.Excludes χ k₀)
    (x : Merger.Ready p m u) (eq : levels S.n = h) (c : Listed s I .stable K₀ n)
    (y : Setting f I .stable b ε) :
    I.card ≤ 2*(K₀*u h) * expense χ k₀ h n m := by
  obtain ⟨J,t,d,rep,z⟩ := Pupil.choose c.toData
  refine TapeRows.pair (s:=s) (b₁:=AngleRows.rounds χ k₀) (C₁:=AngleRows.price χ k₀)
    (B:=Iris.cost m) (N:=Iris.cost m)
    c.mem eq c.band t ?_ ?_
  · apply (x (c.sub t) (pole f false)).map
    rintro L j _ ⟨g,key,k,a,l,q⟩
    rw [eq] at q
    exact first g₀ space g₁ (c.toData.sub (j.trans t)) (y.sub (j.trans t)) (d.sub j) l q
  apply (x c (pole f false ∘ rep)).map
  rintro L j _ ⟨g,key,k,a,l,q⟩
  rw [eq] at q
  exact second g₀ space k₀ (c.toData.sub j) (y.sub j) (z.sub j) l q.long

end
end Voronoi.StableRows
