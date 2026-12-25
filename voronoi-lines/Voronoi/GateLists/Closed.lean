import Voronoi.GateLists.Entrance
import Voronoi.ReturnLists.Finish

/-!
# The estimate for visits without a return uses three positions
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

open Mast Peak

theorem closed (z : GainRows.Paid p n₀ n) (eq : levels S.n = n₀)
    (o : Branches.Traversal w) (a : Needle.Prices S f.t f.R n) (u : Shelter.Clean f)
    (v : Sorted f I name) (h : units I f.R.short name ≤ m) (l : 1 ≤ n)
    (b : Maxima f I best) :
    ReturnLists.Close I f.R s.coarse s.narrow (given s best) (leaf s)
      (Sentry.Seen s) (Guard.band S) (Again f name) name (w ∘ s.far) f.H (scaleAt s) n₀ m n := by
  subst n₀
  obtain ⟨c,D,q,l₀,z₀⟩ := z
  refine ⟨local_again ..,Mast.times v u o,h.trans (Nat.le_mul_of_pos_right _ l),?_,
    Fine.transform ((s.localTravel a).2.sub v.sub) o,?_,b.known s,fun _ mi => b.rest v.toNames u mi⟩
  · intro i mi j mj h
    exact congrArg w (s.decode (v.sub mi) (v.sub mj) h)
  intro J j free
  exact ⟨c,D,q,l₀,z₀ o (v.toNames.subset j) u free⟩

end
end Voronoi.GateLists
