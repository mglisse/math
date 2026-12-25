import Voronoi.GateLists.Prices
import Voronoi.FineLists.Acquire
import Voronoi.CompassRows.Uses
import Voronoi.SlideRows.Price

/-!
# The fine tests in the presence and absence of witnesses
-/

namespace Voronoi.GateLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I I₁ : Finset (Finset S.label)} {r₁' : Finset S.label → s.Cell}
variable {K₀ D₂ n₀ : ℕ} {name : Finset S.label → ℕ} {best : Finset S.label → Finset S.label}

theorem cells (o : Branches.Traversal w) (g : SlideRows.Paid d h N)
    (v : ∀ i ∈ I, Sentry.Seen s i) :
    FineLists.Cells I f.R s.fine w s.coarse (Guard.band S) h N := by
  obtain ⟨b,J,r,q⟩ := g
  have t (e) ⦃i⦄ (mi : i ∈ I) ⦃j⦄ (mj : j ∈ I) (a : f.R.long e i = f.R.long e j)
      (g : s.coarse i = s.coarse j) := Sentry.pair (v _ mi) (v _ mj) a g
  exact ⟨⟨b,J,r,q o v⟩,fun e _ mi _ mj a g u => (t e mi mj a g).equal u,
    fun e _ mi _ mj a g u => (t e mi mj a g).band u.le⟩

theorem tests (s : Scene f) {w w' : s.Cell → ℕ} (o : Branches.Walks w w')
    (g : SlideRows.Paid d h N) (t : CompassRows.Paid p 0 h N) :
    FineLists.Tests S.M f.R s.coarse s.fine w w' (Sentry.Seen s) (Guard.band S) h N := by
  refine ⟨fun _ _ => cells o.left g,fun _ _ => cells o.right g,?_⟩
  intro I m x r u
  exact t.starts o.left (Sentry.test m x) (fun _ a => ⟨(u _ a).2,(s.chain (m a)).2.1⟩)

end
end Voronoi.GateLists
