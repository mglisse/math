import Voronoi.Tape.Labels

/-!
# The vertex price uses a linear multiple of the original height
-/

namespace Voronoi.Tape

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Suffix
variable {zone : Zone} {b₁ C₁ D₂' : ℕ} {β₁ γ₁ τ : Type}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

def height (h : ℕ) := 2*h+2

theorem marks (sub : I ⊆ S.M) (eq : levels S.n = h) :
    3 * Fintype.card ↥I ≤ 2^height h := by
  rw [Fintype.card_coe]
  have z := (card_le_card sub).trans (Needle.size S)
  rw [eq] at z
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold height; omega : h+2 ≤ height h)
  rw [pow_add] at v
  omega

theorem vertices (s : Scene f) (sub : I ⊆ S.M) (eq : levels S.n = h) :
    Fintype.card (Vertex S.label (Cells s I)) ≤ 2^height h := by
  have a := (card_le_card sub).trans (Needle.size S)
  have v := S.rank_size
  rw [card_univ,eq] at v
  rw [eq] at a
  have z : Fintype.card (Cells s I) ≤ 2^h := by
    rw [Fintype.card_coe]
    exact card_image_le.trans a
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  apply (Nat.add_le_add (Nat.mul_le_mul_left 2 v) (Nat.mul_le_mul v z)).trans
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ h+h)
  rw [height,show 2*h+2 = h+h+2 by omega,pow_add _ (h+h),←pow_add]
  omega

end
end Voronoi.Tape
