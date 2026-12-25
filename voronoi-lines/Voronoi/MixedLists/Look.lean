import Voronoi.MixedBlocks.Uniform
import Voronoi.HighLists.Look

/-!
# Local observations for the mixed projection
-/

namespace Voronoi.MixedLists

open Finset Exponent Exponent.Count Exponent.Nearest MixedBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K D A c M H R C B η δ ξ : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {G : TestGraph S 0} {r s : Fin (S.k+2)}

/-- The reference direction U may be chosen before the pole N. -/
structure Look (S : Sample R3 (some d)) (I : Finset S.label) (l l' : S.label)
    (N U : R3) (C c η δ ξ : ℝ) : Prop where
  data : ∀ x ∈ I, Localized N (S.X I) (S.L x) (S.d I) (S.r I) C
  away : c*S.d I ≤ ‖S.W N I‖
  pin : ‖S.Q I l‖ ≤ δ*S.d I
  far : η*S.d I ≤ ‖S.Q I l'‖
  near : ‖S.T N I-U‖ ≤ ξ/2

def shift (G : TestGraph S 0) (O : R3) : TestGraph (S.inUnits O one_pos) 0 :=
  ⟨G.I,G.J,G.edge,G.i,G.j,G.l,G.m,G.usedL,G.usedR,G.simple,G.capL,G.capR,G.roles,G.left,G.right⟩

theorem left (e f : G.edge) (m : S.Hit I (G.x e) (G.y e)) (h : G.x f ∈ I) :
    G.x f = G.x e := S.s.inj I m.mem h m.left (G.left _ _)

theorem right (e f : G.edge) (m : S.Hit I (G.x e) (G.y e)) (h : G.y f ∈ I) :
    G.y f = G.y e := S.s.inj I m.mem h m.right (G.right _ _)

end
end Voronoi.MixedLists
