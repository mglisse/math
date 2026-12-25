import Voronoi.HighBlocks.Uniform

/-!
# Only the observed marks have to be high
-/

namespace Voronoi.HighLists

open Finset Exponent Exponent.Count Exponent.Nearest HighBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {K B γ ξ : ℝ} {i j : Fin n} {r s : Fin (S.k+2)} {N O P Q : R3}
variable {G : TestGraph S 0} {I : Finset S.label} {l l' : S.label}

/-- Bounds for all contacts at one observed mark. -/
structure HighAt (S : Sample R3 (some d)) (I : Finset S.label) (N : R3) (K : ℝ) : Prop where
  diam : S.d I ∈ Set.Icc (1:ℝ) 2
  tall : 2*K ≤ S.Z N I
  high : ∀ x ∈ I, Tall.High N (S.L x) (S.X I) (S.Z N I) K

/-- Only the two designated contacts have to meet the two specified balls. -/
structure Look (S : Sample R3 (some d)) (I : Finset S.label) (l l' : S.label)
    (N O P Q : R3) (K ξ : ℝ) : Prop extends HighAt S I N K where
  center : dist (S.W N I) O < ξ/2
  left : dist (Tall.axis N (S.X I) (S.L l)) P < ξ/2
  right : dist (Tall.axis N (S.X I) (S.L l')) Q < ξ/2

def restrict (G : TestGraph S 0) {U : Finset (Finset S.label)} (a : U ⊆ S.M) :
    TestGraph (S.within U a) 0 :=
  ⟨G.I,G.J,G.edge,G.i,G.j,G.l,G.m,G.usedL,G.usedR,G.simple,G.capL,G.capR,G.roles,G.left,G.right⟩

end
end Voronoi.HighLists
