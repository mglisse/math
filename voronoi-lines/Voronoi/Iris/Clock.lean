import Voronoi.Iris.Color
import Voronoi.Tape.Index

/-!
# Time increases with angular accuracy
-/

namespace Voronoi.Iris

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}

def time (I : Finset (Finset S.label)) (f : Model S p) :=
  Tape.rank I (fun i => -level f i)

theorem later (a : i ∈ I) (b : j ∈ I) :
    time I f i < time I f j ↔ level f j < level f i := by
  rw [time,Tape.rank_lt a b,neg_lt_neg_iff]

theorem after (a : i ∈ I) (b : j ∈ I) :
    time I f i ≤ time I f j ↔ level f j ≤ level f i := by
  rw [←not_lt,later b a,not_lt]

theorem tied (a : i ∈ I) (b : j ∈ I) :
    time I f i = time I f j ↔ level f i = level f j := by
  rw [time,Tape.rank_eq a b,neg_inj]

theorem exact_at (a : i ∈ I) (b : j ∈ I)
    (u : cube g f i ≤ A₁) (v : cube g f j ≤ A₁) (t : time I f i = time I f j) :
    cube g f i = cube g f j :=
  Node.ancestors u v (congrArg (fun l => g.height (l+32)) ((tied a b).mp t))

theorem below_at (a : i ∈ I) (b : j ∈ I)
    (u : cube g f i ≤ A₁) (v : cube g f j ≤ A₁) (t : time I f i ≤ time I f j) :
    cube g f i ≤ cube g f j :=
  (share le_rfl ((after a b).mp t) u v).le.trans (ancestor ((after a b).mp t) g)

namespace Grid
variable (c : Grid f I q g m)
include c

theorem next (a : i ∈ I) (b : j ∈ I) (t : time I f i < time I f j) :
    10^120 * theta f j < theta f i :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (large m) (tp f (c.mem b)).le)
    (c.split b a ((later a b).mp t))

theorem within (a : i ∈ I) (b : j ∈ I) (t : time I f i ≤ time I f j) :
    theta f j ≤ 16 * theta f i :=
  (Ticks.upper _).le.trans (by
    rw [Ticks.succ]
    exact mul_le_mul_of_nonneg_left ((Ticks.grow ((after a b).mp t)).trans
      (Ticks.lower (tp f (c.mem a)))) (by norm_num))

end Grid

end
end Voronoi.Iris
