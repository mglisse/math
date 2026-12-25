import Voronoi.GainRows.Words

/-!
# Sorting visits independently on each pair of lines
-/

namespace Voronoi.GainRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Mast Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {O : Z → R3} {T : Z → ℝ}
variable {name : Finset S.label → ℕ}

structure Sheets (s : Scene f) (I : Finset (Finset S.label)) (name : Finset S.label → ℕ)
    (X : Fin n → Z → Finset S.label) (V : Bool → Z → β) (l : Z → S.label × S.label)
    (E : Finset Z) (w : s.Cell → ℕ) : Prop where
  names : Names f I name
  clean : Shelter.Clean f
  free : Revisits.Free I (Again f name)
  ord : Branches.Traversal w
  rows : RunLists.Observed I (w ∘ s.far) f.R.short (fun i j => name i = name j) X V l E

def cells (s : Scene f) (X : Fin n → Z → Finset S.label) (i : Fin n) (x : Z) := s.far (X i x)

def visit (s : Scene f) (X : Fin n → Z → Finset S.label) (cap : Strips.steps D b ≤ n)
    (i : Fin (b+1)) (x : Z) := X (RankRows.pick (cells s X) cap i x) x

def center (s : Scene f) (X : Fin n → Z → Finset S.label) (cap : Strips.steps D b ≤ n)
    (x : Z) := (s.far (visit s X cap 0 x)).center

def sizeAt (s : Scene f) (X : Fin n → Z → Finset S.label) (cap : Strips.steps D b ≤ n)
    (x : Z) := 1000*scaleAt s (visit s X cap 0 x)

namespace Sheets

variable (q₀ : Sheets s I name X V l E w)
include q₀

theorem close (i j) (m : x ∈ E) (o) :
    dist (cells s X i x).center (point f o (X j x)) ≤ 100*(cells s X i x).radius :=
  Gain.covered s q₀.names (q₀.rows.mem _ _ m) (q₀.rows.mem _ _ m)
    ((q₀.rows.label _ _ m).trans (q₀.rows.label _ _ m).symm) (q₀.rows.same _ _ _ m) o

theorem columns (j o) : RankRows.Columns (cells s X) V E w (fun x => point f o (X j x)) 100 :=
  RankRows.columns q₀.ord q₀.rows fun i _ m => q₀.close i j m o

end Sheets

end
end Voronoi.GainRows
