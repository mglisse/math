import Voronoi.Iris.Clock

/-!
# A connected component lies in one angular cell at the cutoff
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

def clock (I : Finset (Finset S.label)) (f : Model S p) (x : I) := time I f x.val

def Linked (f : Model S p) (g : Canopy.Net R3) (R : ↥I → ↥I → Prop) :=
  ∀ ⦃x y⦄, R x y → ∃ A : g.Cell, cube g f x.val ≤ A ∧ cube g f y.val ≤ A

theorem path (r : Linked f g R₁) (a : i ∈ I)
    (w : Suffix.Path (clock I f) R₁ (time I f i) x₀ y₀) :
    region g f (level f i) x₀.val = region g f (level f i) y₀.val := by
  apply Suffix.fixed (f:=fun x : I => region g f (level f i) x.val) w
  intro x y tx ty z
  obtain ⟨A,u,v⟩ := r z
  exact share ((after a x.property).mp tx) ((after a y.property).mp ty) u v

theorem stay (r : Linked f g R₁)
    (w : Suffix.Path (clock I f) R₁ (clock I f x₀) x₀ y₀) :
    cube g f x₀.val ≤ cube g f y₀.val := by
  have t := Suffix.valid w le_rfl
  exact (path r x₀.property w).le.trans
    (ancestor ((after x₀.property y₀.property).mp t) g)

theorem Grid.record (c : Grid f I q g m) (r : Linked f g R₁)
    (w : Suffix.Path (clock I f) R₁ (clock I f x₀) x₀ y₀) :
    theta f y₀.val ≤ 16 * theta f x₀.val ∧
    delta f false x₀.val y₀.val ≤ 10^40 * theta f x₀.val :=
  ⟨c.within x₀.property y₀.property (Suffix.valid (u:=clock I f) w le_rfl),
    c.close x₀.property y₀.property ((stay r w).trans (contains ..))⟩

end
end Voronoi.Iris
