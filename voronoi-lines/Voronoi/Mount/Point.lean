import Voronoi.Overlay.Pieces
import Voronoi.Banded.Inside
import Voronoi.ContactOrder.Grid

/-!
# Placing one common spatial coordinate above the two contact coordinates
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

structure Base (S : Sample R3 χ) (E : Type) [MetricSpace E] where
  plan : Banded.Plan S
  key : Finset S.label → E
  eq : ∀ i j, key i = key j ↔ plan.group i = plan.group j
  R : ℝ
  wide : plan.Wide R
  far : ∀ i j, key i ≠ key j → R ≤ dist (key i) (key j)

namespace Base
variable (p : Base S E)

def atMark (u : Time S) := p.key (mark S u)

def place (x : S.label) (u : Time S) := (p.atMark u,p.plan.data x u)

theorem low (x : S.label) (u v) :
    dist (p.atMark u) (p.atMark v) ≤ dist (p.place x u) (p.place x v) := le_max_left ..

theorem equal (h : dist (p.place x u) (p.place x v) < p.R) : p.plan.idx u = p.plan.idx v := by
  apply (p.eq _ _).mp
  by_contra e
  exact h.not_ge ((p.far _ _ e).trans (p.low x _ _))

end Base

end
end Voronoi.Mount
