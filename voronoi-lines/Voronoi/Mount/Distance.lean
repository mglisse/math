import Voronoi.Mount.Point

/-!
# The metric below and above the threshold
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [MetricSpace E] {u v : Time S}

namespace Base
variable (p : Base S E)

theorem localize (x : S.label) (eq : p.plan.idx u = p.plan.idx v) :
    dist (p.place x u) (p.place x v) =
      dist (p.plan.place p.R x u) (p.plan.place p.R x v) := by
  have a : p.atMark u = p.atMark v := (p.eq _ _).mpr eq
  rw [p.plan.close _ _ eq,place,place,Prod.dist_eq]
  dsimp only
  rw [a,dist_self,max_eq_right dist_nonneg]

theorem outside (x : S.label) (d : p.plan.idx u ≠ p.plan.idx v) :
    dist (p.place x u) (p.place x v) = dist (p.atMark u) (p.atMark v) := by
  have g : p.R ≤ dist (p.atMark u) (p.atMark v) :=
    p.far _ _ (fun h => d ((p.eq _ _).mp h))
  exact max_eq_left ((p.wide.2 _ _ _).le.trans g)

theorem large (h : p.R ≤ dist (p.place x u) (p.place x v)) :
    dist (p.place x u) (p.place x v) = dist (p.atMark u) (p.atMark v) :=
  Overlay.left (p.wide.2 x u v) h

theorem short (h : dist (p.place x u) (p.place x v) < p.R) :
    dist (p.place x u) (p.place x v) =
      dist (p.plan.place p.R x u) (p.plan.place p.R x v) :=
  p.localize x (p.equal h)

end Base

end
end Voronoi.Mount
