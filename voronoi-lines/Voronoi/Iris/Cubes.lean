import Voronoi.Iris.Size
import Voronoi.Canopy.Choose

/-!
# The angular tree at a mark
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

def cube (g : Canopy.Net R3) (f : Model S p) (i : Finset S.label) :=
  g.cell (pole f false i) (high f i)

def leaf (g : Canopy.Net R3) (f : Model S p) (i : Finset S.label) :=
  g.leaf (pole f false i)

def region (g : Canopy.Net R3) (f : Model S p) (l : ℤ) (i : Finset S.label) :=
  g.cell (pole f false i) (l+32)

theorem contains (g : Canopy.Net R3) (f : Model S p) (i : Finset S.label) :
    cube g f i ≤ leaf g f i := g.contains _ _

theorem ancestor (a : level f i ≤ j₀) (g : Canopy.Net R3) :
    region g f j₀ i ≤ cube g f i := g.nested _ (add_le_add_left a 32)

theorem share (a : level f i ≤ j₀) (b : level f j ≤ j₀)
    (u : cube g f i ≤ A₁) (v : cube g f j ≤ A₁) :
    region g f j₀ i = region g f j₀ j :=
  Node.ancestors ((ancestor a g).trans u) ((ancestor b g).trans v) rfl

structure Grid (f : Model S p) (I : Finset (Finset S.label))
    (q : Finset S.label → R3) (g : Canopy.Net R3) (m : ℕ) : Prop where
  mem : I ⊆ S.M
  cells : Canopy.Regions I g (pole f false) q (low f) (high f) (high f)
  apart : Canopy.Apart I g (pole f false) (low f) (10^90)
  color : ∀ i ∈ I, ∀ j ∈ I,
    Notches.shade (m+100) (level f i) = Notches.shade (m+100) (level f j)

theorem bounds (f : Model S p) (i : Finset S.label) : low f i ≤ high f i := by
  unfold low high
  omega

namespace Grid
variable (c : Grid f I q g m)
include c

theorem sub (j : J₁ ⊆ I) : Grid f J₁ q g m :=
  ⟨j.trans c.mem,c.cells.sub j,c.apart.sub j, fun _ u _ v => c.color _ (j u) _ (j v)⟩

theorem inside (a : i ∈ I) : g.Within (high f i) :=
  c.cells.span i a _ (bounds ..) le_rfl

theorem below (a : i ∈ I) : g.Within (low f i) :=
  c.cells.span i a _ le_rfl (bounds ..)

theorem radius (a : i ∈ I) : (cube g f i).radius = size f i :=
  g.level (c.inside a) _

theorem pad (a : i ∈ I) (y : Y ∈ g.S) (d : dist Y (pole f false i) ≤ 10^31 * theta f i) :
    cube g f i ≤ g.leaf Y := by
  unfold cube
  have v : dist Y (pole f false i) ≤ size f i/8 := by
    linarith only [d,(sizes f (c.mem a)).1,tp f (c.mem a)]
  rw [c.cells.padded _ a _ y v]
  exact g.contains _ _

theorem split (a : i ∈ I) (b : j ∈ I) (l : level f i < level f j) :
    ratio m * theta f i < theta f j := jump (c.mem a) (c.mem b) (c.color i a j b) l

end Grid

end
end Voronoi.Iris
