import Voronoi.Scalar.Row

/-!
# Scalar widths on the normals of an observation
-/

namespace Voronoi.Scalar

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
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

def mode (zone : Zone) := decide (zone = .middle)

theorem eq_size (f : Model S p) (h : zone ≠ .stable) (i) :
    span f zone i = Rings.size f (mode zone) i := by
  cases zone <;> first | rfl | contradiction

theorem eq_error (f : Model S p) (h : zone ≠ .stable) (i) :
    width f zone i = Rings.error f (mode zone) i :=
  congrArg (· / S.r i) (eq_size f h i)

theorem enlarge (f : Model S p) (h : zone ≠ .stable) (mi : i ∈ S.M) :
    10^100*S.d i ≤ span f zone i :=
  (mul_le_mul_of_nonneg_left (Rings.under f mi) (by norm_num : (0:ℝ) ≤ 10^100)).trans
    ((Rings.basic f (mode zone) mi).trans_eq (eq_size f h i).symm)

theorem contract (f : Model S p) (h : zone ≠ .stable) (mi : i ∈ S.M) :
    10^100*width f zone i ≤ theta f i := by
  rw [Pointer.width,theta,←mul_div_assoc,eq_size f h]
  exact div_le_div_of_nonneg_right ((Bend.gap f mi
    (by cases mode zone <;> decide : Rings.exponent (mode zone) < 1000)).trans
    (Bend.pressure f mi)) (S.positive_r _ mi).le

theorem exchange (f : Model S p) (h : zone ≠ .stable) (mi : i ∈ S.M) (e) :
    dist (pole f e i) (pole f false i) ≤ width f zone i := by
  rw [eq_error f h]
  exact Rings.change f e (mode zone) mi

theorem cap (p : Plot.Parameters χ) : Rings.Cap p (10^50) := by
  refine ⟨by norm_num,le_trans (b:=Ticks.pow16 50) (by norm_num [Ticks.pow16])
    (Ticks.grow ?_)⟩
  have := p.large
  omega

end
end Voronoi.Scalar
