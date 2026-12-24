import Voronoi.Notches.Code
import Voronoi.Canopy.Colors

/-!
# Angular scales on a fixed logarithmic grid
-/

namespace Voronoi.Iris

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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

def level (f : Model S p) (i : Finset S.label) := Ticks.tick (theta f i)
def high (f : Model S p) (i : Finset S.label) := level f i + 32
def low (f : Model S p) (i : Finset S.label) := level f i - 32

def size (f : Model S p) (i : Finset S.label) := Ticks.pow16 (high f i)
def small (f : Model S p) (i : Finset S.label) := Ticks.pow16 (low f i)

theorem sizes (f : Model S p) (mi : i ∈ S.M) :
    10^37 * theta f i ≤ size f i ∧ size f i ≤ 10^39 * theta f i ∧
    theta f i ≤ 10^40 * small f i ∧ 10^38 * small f i ≤ theta f i := by
  have a := Ticks.lower (tp f mi)
  have c := Ticks.upper (theta f i)
  rw [Ticks.succ] at c
  have h : Ticks.pow16 32 = 340282366920938463463374607431768211456 :=
    by norm_num [Ticks.pow16]
  unfold size high small low level
  rw [Ticks.add,Ticks.sub,h]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,c,tp f mi]

def ratio (m : ℕ) := Ticks.pow16 ((m+100:ℕ) : ℤ)

theorem large (m : ℕ) : 10^120 ≤ ratio m :=
  le_trans (b:=Ticks.pow16 100) (by norm_num [Ticks.pow16]) (Ticks.grow (by omega))

theorem same (mi : i ∈ S.M) (a : level f i = level f j) :
    theta f j ≤ 16*theta f i := Ticks.same (tp f mi) a

theorem jump (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : Notches.shade (m+100) (level f i) = Notches.shade (m+100) (level f j))
    (l : level f i < level f j) : ratio m * theta f i < theta f j :=
  Ticks.gap (tp f mi) (tp f mj) (Notches.jump a l)

end
end Voronoi.Iris
