import Voronoi.SlideRows.Center

/-!
# A linear number of fine observations suffices for the radial test
-/

namespace Voronoi.SlideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression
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
variable {I : Finset (Finset S.label)} {D : ℕ} {u₀ : Z → Fin n} {u₁ : Fin b → Z → Fin n}
variable {Y : Z → R3} {T : Table S Z b} {r₁ : Fin b → Z → ℝ}

variable (all : ∀ i ∈ I, Sentry.Seen s i)
variable (g : RunLists.Observed I (w ∘ s.fine) (f.R.long e)
    (fun i j => s.coarse i = s.coarse j) X V l E)
include all g

theorem gather (ord : Branches.Traversal w)
    (cfg : Setup G ε) (pack : RankRows.Setup R3 D (10^23) (RankRows.gapSize (10^23) G))
    (cap : Strips.steps D b ≤ n) :
    ∃ (T : Table S Z b) (Y : Z → R3), RadialMoves.Moves T V E 1 Y ε := by
  have pos : 0 < G := by linarith only [cfg.big]
  obtain ⟨r,h⟩ := smallest s X ((by unfold Strips.steps; positivity : 0 < Strips.steps D b).trans_le cap)
  obtain ⟨v,u,d,c⟩ := RankRows.select (columns all g ord h) pack cap
    (by linarith only [cfg.big] : 1 ≤ G)
  have size (z) (m : z ∈ E) (i) : G*(s.fine (X (r z) z)).radius ≤ (s.fine (X (u i z) z)).radius :=
    (mul_le_mul_of_nonneg_left (h z (v z)) pos.le).trans (d z m i)
  exact ⟨_,_,moves cfg (seen all g r u) c (fun _ m i a => center all g cfg size m i a)⟩

end
end Voronoi.SlideRows
