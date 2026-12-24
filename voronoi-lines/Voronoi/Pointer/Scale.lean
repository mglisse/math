import Voronoi.Pointer.Cost

/-!
# The stable range uses the angle of the test
-/

namespace Voronoi.Pointer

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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem stable_width (mi : i ∈ S.M) (thin : Thin f margin i) (h : Uses f .stable i) :
    10^200*f.width i ≤ f.a i*f.len i := by
  rcases thin with y|y
  · exact y.le
  have t : f.t i ≤ f.H i := (le_mul_of_one_le_left (f.pt mi).le
    (by norm_num [Batch.cutoff] : 1 ≤ Batch.cutoff)).trans h
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (f.ps mi).le) (f.pa mi).le
  rw [f.identity mi] at a
  apply y.le.trans
  rw [f.group.size _ mi]
  linarith only [a]

def slope (f : Model S p) (i : Finset S.label) (α : ℝ) :=
  angle f i / (2*α)

theorem stable (mi : i ∈ S.M) (h : Uses f .stable i)
    (lo : 10^16*angle f i ≤ α) (hi : α ≤ 10^60*theta f i) (e : Bool) :
    Steering.Stable (ball f e mi) (site f (!e) i) α := by
  constructor
  · rw [ratio]; exact ap f mi
  · rw [ratio]; exact lo
  rw [partner,ratio,←mul f mi]
  have v : 100*α ≤ normed f i := by
    have q := div_le_div_of_nonneg_right (show Batch.cutoff*f.t i ≤ f.H i from h)
      (S.positive_r _ mi).le
    rw [mul_div_assoc] at q
    change Batch.cutoff * theta f i ≤ normed f i at q
    unfold Batch.cutoff at q
    linarith only [hi,q,tp f mi]
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left v (f.ps mi).le

theorem slope_eq (f : Model S p) (mi : i ∈ S.M) (e : Bool) (α : ℝ) :
    Steering.slope (ball f e mi) (site f (!e) i) α = slope f i α := by
  rw [Steering.slope,ratio,slope]

end
end Voronoi.Pointer
