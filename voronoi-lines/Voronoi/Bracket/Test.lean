import Voronoi.Bracket.Parallel
import Voronoi.Watch.Sample

/-!
# A regular comparison between two original directions
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}
open Arena
variable {f : Frame R3} {A B C D G L ω : ℝ}
variable {χ : Option ℕ} {S : Sample R3 χ} {x y : S.label}
variable {i : Finset S.label}

/-- The order on the projected directions is weak, including at a tie. -/
structure Test (f : Frame R3) (A B ε : ℝ) (u v : Site R3) (Z : R3) : Prop where
  left : Framed f A u
  right : Framed f A v
  base : u.foot Z = Z
  sign : |ε| = 1
  offset : Regular f A B (perp v Z)
  order : ∀ ⦃N α⦄, Aim f A B N α →
    α*‖u.u-v.u‖ ≤ 4*(ε*(inner ℝ N u.u-inner ℝ N v.u))

theorem test {h : ℕ} {l d : Fin h → ℝ} {w : Fin h} {G₁ : Fin h → S.label → ℝ}
    (m : Advice S f l d (origins S) G₁) (q : |ε| = 1)
    (t : (S.L x).foot Z = Z)
    (o : Arena.signed ε G₁ w y ≤ Arena.signed ε G₁ w x)
    (u : Framed f (l w) (S.L x)) (v : Framed f (l w) (S.L y))
    (p : Regular f (l w) (d w) (perp (S.L y) Z))
    (r : Regular f (l w) (d w) ((S.L x).u-(S.L y).u)) :
    Test f (l w) (d w) ε (S.L x) (S.L y) Z :=
  ⟨u,v,t,q,p,fun _ _ h => Bearing.order m q r v u (cone h) o⟩

theorem Test.side (t : Test f A B ε (S.L x) (S.L y) Z)
    (mi : i ∈ S.M) (my : y ∈ i) (g : Aim f A B (normal S i y) α)
    (w : 2*dist (S.Q i y) Z ≤ M) (l : 100*M ≤ S.r i*α) :
    Side f A B α (S.L x) (S.L y) Z (slice (S.L x) (normal S i y)) M ε :=
  Bracket.side (atMark mi my) t.left t.right g t.base (at_safe mi my x) t.sign w l
    (t.order g) t.offset

end
end Voronoi.Bracket
