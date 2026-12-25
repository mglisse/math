import Voronoi.RankRows.Test
import Voronoi.RadialMoves.Estimate
import Voronoi.Sentry.Repeat

/-!
# The smallest fine cell supplies one reference point for the pair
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

theorem near (s : Scene f) (p : Beam.Pair f e i i') (r : (s.fine i).radius ≤ (s.fine i').radius) :
    dist (s.fine i').center (f.pos i) ≤ 10^23*(s.fine i').radius := by
  have g : dist (s.fine i').center (f.pos i') ≤ 2*(s.fine i').radius :=
    s.near p.later (s.contains ..)
  linarith only [g,(s.low p.mem).2,(s.low p.later).2,p.shift.1,r,(s.fine i').pos,
    dist_triangle_right (s.fine i').center (f.pos i) (f.pos i')]

theorem smallest (s : Scene f) (X : Fin n → Z → Finset S.label) (pos : 0 < n) :
    ∃ r : Z → Fin n, ∀ z i, (s.fine (X (r z) z)).radius ≤ (s.fine (X i z)).radius := by
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  choose r _ h using fun z => exists_min_image univ (fun i => (s.fine (X i z)).radius) univ_nonempty
  exact ⟨r,fun z i => h z i (mem_univ _)⟩

end
end Voronoi.SlideRows
