import Voronoi.GateLists.Joined

/-!
# Counting the marks that survive the initial exclusion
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
open Gate (Bundle Task Records split fine cost)

theorem free (z : Task p h n m) (t : Entrance p F h n) (eq : levels S.n = h)
    (tree : Branches.Tree s.Cell F) (o : Branches.Walks w w') (u : Shelter.Clean f)
    {A : Bool → Finset S.label → s.Cell}
    (v : PairLists.Stock S.M f.R w s.coarse s.bottom A h K₀ n)
    (start : Lanes.File S.M s.fine s.bottom f.R.short w w' K₀ n) :
    S.M.card ≤ K₀*fine n m := by
  letI : Nonempty s.Cell := ⟨s.net.leaf 0⟩
  have a := t.prices eq f.roles f.measured
  have top (i) (mi : i ∈ S.M) : s.wide i ≤ s.coarse i := by
    obtain ⟨_,_,_,_,_,r,g,l⟩ := s.chain mi
    exact (l.trans g).trans r
  have hi (i) (mi : i ∈ S.M) : s.coarse i ≤ s.fine i := by
    obtain ⟨_,_,r,g,l,_⟩ := s.chain mi
    exact (l.trans g).trans r
  have lo (i) (mi : i ∈ S.M) : s.fine i ≤ s.bottom i := (s.chain mi).2.1
  obtain ⟨J,j,b,y⟩ := FineLists.obtain_fine tree o f.roles.valid v start top hi lo
    v.below lo (Shelter.stretch s) (t.wide.wide s o u) (tests s o t.seen t.starts)
    a.band (s.localTravel a).1
  exact (b.trans (Nat.add_le_add_left (joined z t.gain eq o.left a u t.positive j y) _)).trans_eq
    (by unfold fine; ring)

end
end Voronoi.GateLists
