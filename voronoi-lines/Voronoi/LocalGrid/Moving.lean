import Voronoi.LocalGrid.Fixed

/-!
# Following a change to the terminal chain
-/

namespace Voronoi.LocalGrid

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork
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
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

omit [Fintype α] in
theorem cost_test (J : Route F) (k : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (p : F.Paths) (r : 2 ≤ b)
    (test : Test g A (D*2) b C) :
    LocalWindows.Test id (appear (J.prior P) (J.dest P) level) ((J.prior P).image (J.dest P)) b C := by
  apply limit k pack cmp r test (fun _ m => J.seen q ((J.before P).mp m).1)
  intro t z w a b e d
  obtain ⟨u,mu,v,mv,tu,x,l,r,p1,e1⟩ := J.crosses q p a
  obtain ⟨i,mi,j,mj,ti,y,l',r',p2,e2⟩ := J.crosses q p b
  have s := Route.through mu mv mi mj tu ti l r l' r' p1 p2
    (e1.trans ((Prod.ext e d).trans e2.symm))
  exact x.symm.trans ((congrArg (pair P) (J.const s)).trans y)

end
end Voronoi.LocalGrid
