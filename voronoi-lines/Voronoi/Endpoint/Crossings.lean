import Voronoi.Endpoint.Routes
import Voronoi.Endpoint.Fixed

/-!
# A product cell traversed by two paths identifies their common portion
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork.Route

variable [Nonempty ι] (J : Route F)

theorem unique (q : g.Due A P) (m : u ∈ J.prior P) (n : v ∈ J.prior P)
    (e : J.dest P u = J.dest P v) : F.top u = F.top v := by
  have h := own_pair q (J.last u)
  have k := own_pair q (J.last v)
  change J.dest P u = (J.last v).pair P at e
  have w : (J.last u).Sees ((J.last v).pair P) := e ▸ (show (J.last u).Sees (J.dest P u) from h)
  rcases le_total (J.last u).level (J.last v).level with l | l
  · exact J.one q m n e (comparable w k l)
  · exact (J.one q n m e.symm (comparable k w l)).symm

theorem crosses (q : g.Due A P) (p : F.Paths)
    (h : Straddles (J.prior P) (J.dest P) t z) :
    ∃ u ∈ F.nodes, ∃ v ∈ F.nodes, F.top u = F.top v ∧
      J.dest P u = z ∧ u.level ≤ t ∧ t < v.level ∧ u ≤ v ∧
      place t u = (labels z,g.square z t) := by
  obtain ⟨u,m,v,n,rfl,e,l,r⟩ := h
  have a := ((J.before P).mp m).1
  have b := ((J.before P).mp n).1
  have s := J.unique q m n e.symm
  have w := J.seen q a
  refine ⟨u,a,v,b,s,rfl,l,r,?_,?_⟩
  · exact (p _ a _ b s).resolve_right (fun z => r.not_ge (z.1.trans l))
  · rw [place,w.1,g.at_square (g.tracks w.2 l)]

omit [Nonempty ι] in
theorem through (m : u ∈ F.nodes) (mv : v ∈ F.nodes) (n : w ∈ F.nodes) (mw : y' ∈ F.nodes)
    (tu : F.top u = F.top v) (tw : F.top w = F.top y')
    (l : u.level ≤ t) (r : t < v.level) (l' : w.level ≤ t) (r' : t < y'.level)
    (p : u ≤ v) (p' : w ≤ y') (d : place t u = place t w) : F.top u = F.top w := by
  have x := below_place _ _ _ _ p r.le l' d
  have y := below_place _ _ _ _ p' r'.le l d.symm
  rcases IsWood.compare x p' with e|e
  · have g := (F.segment n x (e.trans (by
      rw [tw]
      exact F.up mw))).2
    exact tu.trans g
  · have g := (F.segment m y (e.trans (by
      rw [tu]
      exact F.up mv))).2
    exact (tw.trans g).symm

theorem cost_test [Fintype α] [Fintype ι] (k : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (p : F.Paths) (r : 2 ≤ b)
    (test : g.Test A (D*2) b C) :
    Limit ((J.prior P).image (J.dest P)) (appear (J.prior P) (J.dest P) level) b C := by
  apply Fork.limit k pack cmp r test (fun _ m => J.seen q ((J.before P).mp m).1)
  intro t z w a b e d
  obtain ⟨u,mu,v,mv,tu,x,l,r,p1,e1⟩ := J.crosses q p a
  obtain ⟨i,mi,j,mj,ti,y,l',r',p2,e2⟩ := J.crosses q p b
  have s := through mu mv mi mj tu ti l r l' r' p1 p2
    (e1.trans ((Prod.ext e d).trans e2.symm))
  exact x.symm.trans ((congrArg (pair P) (J.const s)).trans y)

end Fork.Route

end
end Voronoi.Endpoint
