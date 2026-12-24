import Voronoi.Gain.Spacing
import Voronoi.ContactOrder.Words

/-!
# Selecting a common comparison to the ball radius
-/

namespace Voronoi.Gain

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}
variable {a₃ : Fin n → Finset S.label}
variable {F₁ : Finset (S.label × S.label)}

def length (c₀ : Settings p) := 10002*(2*c₀.rows)
def rows (c₀ : Settings p) := Fintype.card Bool * length c₀ + 1
def charge (c₀ : Settings p) (h : ℕ) := c₀.cost h * (2*(Fintype.card Bool)^rows c₀)

theorem slow (c₀ : Settings p) : Repetition.Small (charge c₀) :=
  c₀.slow_cost.mul (.const _)

theorem graph {A : Fin (rows c₀) → E₀ → Finset S.label}
    (b : Table s c₀ I name A O T) : Timeline.Cheap E₀ (charge c₀ (levels S.n)) := by
  let code (e) (i) := if h : e ∈ E₀ then decide (S.d (A i ⟨e,h⟩) ≤ T) else false
  refine ContactOrder.words (H:=E₀) (m:=length c₀) code (Nat.lt_succ_self _) ?_
  intro F j _ g same
  apply (b.sub j g).uniform (Nat.le_succ _)
  intro x
  let y : E₀ := ⟨x.val,j x.prop⟩
  have v (t) : decide (S.d (A (g t) y) ≤ T) = decide (S.d (A (g 0) y) ≤ T) := by
    have l := same _ x.prop _ x.prop t 0
    simpa only [code,dif_pos (j x.prop)] using l
  by_cases h : S.d (A (g 0) y) ≤ T
  · exact .inl fun t => of_decide_eq_true ((v t).trans (decide_eq_true h))
  exact .inr fun t => le_of_not_ge (of_decide_eq_false ((v t).trans (decide_eq_false h)))

end
end Voronoi.Gain
