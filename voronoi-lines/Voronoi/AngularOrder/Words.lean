import Voronoi.AngularOrder.Rows

/-!
# The short pair test with a uniform choice of angular regime
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}
variable {B₀ : g.Cell}
variable {d₀ : Finset S.label → ℝ} {F₀ : Finset (S.label × S.label)}

def count (u : Test p) := Fintype.card Bool * (2*u.rows) + 1
def charge (u : Test p) (h : ℕ) := density (u.rate h) * (2*(Fintype.card Bool)^count u)

theorem slow (u : Test p) : Repetition.Small (charge u) :=
  (Repetition.Small.costs u.slow.density).mul (.const _)

theorem Rows.uniform (a : Rows u f I O big v b k d₀ A₀) (l : 2*u.rows ≤ n)
    (same : ∀ i x j y,
      (AngularTest.view f (normalAt f k) (A₀ i x) ≤ radius u f big (A₀ i x)) ↔
      (AngularTest.view f (normalAt f k) (A₀ j y) ≤ radius u f big (A₀ j y))) :
    Timeline.Cheap E₀ (density (u.rate (levels S.n))) := by
  rcases b with _|e
  case some => exact a.ordinary (by omega) (a.distant e rfl)
  obtain ⟨rfl,rfl,all,w⟩ := a.task rfl
  by_cases z : ∀ i x, AngularTest.view f (normalAt f k) (A₀ i x) ≤ radius u f true (A₀ i x)
  · obtain ⟨H,r⟩ := room u a.group
    apply earlier l r a.core a.group.mem all w a.mem a.edge z
    intro i j h x y
    exact small (a.outer i x) (a.outer j y) u (a.group.mem (a.mem j y)) (a.apart i j h x y) (z j y)
  apply a.ordinary (by omega)
  intro i x
  have t := a.edge i x
  rw [←show f.R.x (A₀ i x) = x.val.1 from congrArg Prod.fst t]
  apply short (a.outer i x) u (a.group.mem (a.mem i x))
  exact lt_of_not_ge (fun d => z fun j y => (same i x j y).mp d)

theorem Rows.graph {A : Fin (count u) → E₀ → Finset S.label}
    (a : Rows u f I O big v b k d₀ A) : Timeline.Cheap E₀ (charge u (levels S.n)) := by
  let code (e) (i) := if h : e ∈ E₀ then decide
    (AngularTest.view f (normalAt f k) (A i ⟨e,h⟩) ≤ radius u f big (A i ⟨e,h⟩)) else false
  refine ContactOrder.words (H:=E₀) (m:=2*u.rows) code (Nat.lt_succ_self _) ?_
  intro F j _ g same
  apply (a.sub j g).uniform (Nat.le_succ _)
  intro i x l y
  have d := same _ x.prop _ y.prop i l
  simpa only [code,dif_pos (j x.prop),dif_pos (j y.prop),decide_eq_decide] using d

end
end Voronoi.AngularOrder
