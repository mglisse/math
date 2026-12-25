import Voronoi.GateLists.Closed

/-!
# Retaining the band on small pairs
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

theorem sorted (z : Task p h n m) (c : GainRows.Paid p h n) (eq : levels S.n = h)
    (o : Branches.Traversal w) (a : Needle.Prices S f.t f.R n)
    (u : Shelter.Clean f) (l : 1 ≤ n) (v : Mast.Sorted f I name)
    (d : units I f.R.short name ≤ K₀) (r : Records s I r₁' h K₀ n) :
    I.card ≤ K₀*Revisits.smaller n m := by
  obtain ⟨b,t⟩ := Peak.maxima f I
  obtain ⟨J,j,y,g,long,x,x',_,short⟩ := ReturnLists.close r
    (closed c eq o a u v d l t)
  have pay : J.card ≤ K₀*(Revisits.closeCount n+1)*m := by
    refine z s eq u J _ ⟨j.trans v.sub,r.single.sub j,long,.inl ⟨?_,?_⟩⟩
    · exact fun _ h => Peak.final v.toNames u t (j h) (g _ h).1 (g _ h).2
    refine (show units J f.R.short (Guard.band S) ≤ units J f.R.short
      (fun i => (x i,x' i,Guard.band S i)) from ?_).trans short
    apply Lanes.reduce
    intro i _ k _ _ e
    exact congrArg (fun z => z.2.2) e
  exact (y.trans (Nat.add_le_add_left pay _)).trans_eq (by unfold Revisits.smaller; ring)

end
end Voronoi.GateLists
