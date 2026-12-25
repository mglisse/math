import Voronoi.GateLists.Free

/-!
# Charging the marks excluded by the initial covering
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

theorem stock (z : Task p h n m) (t : Entrance p (D₂*2) h n) (eq : levels S.n = h)
    (q : Spatial.Packing (R3 × ℝ) 32 D₂) (o : Branches.Walks w w')
    {A : Bool → Finset S.label → s.Cell}
    (sub : I ⊆ S.M) (v : PairLists.Stock I f.R w s.coarse s.bottom A h (f.R.width S.M*n) n) :
    I.card ≤ f.R.width S.M*n*Depot.extra n (fine n m) := by
  letI : Nonempty s.Cell := ⟨s.net.leaf 0⟩
  have tree : Branches.Tree s.Cell (D₂*2) := Node.tree q
  have a := t.prices eq f.roles f.measured
  have u := t.start.fine s eq tree o
  have cover := Shelter.larger s q t.enough
  have large : Depot.Larger I f.R (Shelter.Cover f) s.coarse s.bottom (Guard.band S) n := by
    refine ⟨fun _ a _ b => cover.1 _ (sub a) _ (sub b),?_⟩
    intro L l q law
    obtain ⟨y,H,d,e,g,k⟩ := cover.2 _ (l.trans sub) q
      fun _ m => ⟨sub (law _ m).1,(law _ m).2⟩
    exact ⟨y,H,fun _ m => d _ (sub m),e,g,k⟩
  refine FineLists.remove tree o.left (f.roles.valid.sub sub) v S.d
    (fun _ mi _ mj y => y.order (sub mi) (sub mj)) large (a.band.sub sub) ?_
  intro J j b
  have d := j.trans sub
  obtain ⟨r⟩ := u d ((Double.width J f.R none).trans (f.R.width_sub d))
  refine free z t (s:=s.sub d) eq tree o ?_ (v.sub j) r
  exact fun _ mi _ mj g => b _ mi _ mj
    ((Shelter.cover_sub d).mp g)

end
end Voronoi.GateLists
