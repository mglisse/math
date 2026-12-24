import Voronoi.Pointer.Scale

/-!
# The maximum allowance for a stable observation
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

theorem full (f : Model S p) (mi : i ∈ S.M) : f.a i * theta f i * f.len i =
    S.d i * angle f i := by
  rw [theta,angle,f.group.size _ mi]
  ring

theorem stable_cost (mi : i ∈ S.M) (thin : Thin f margin i) (h : Uses f .stable i)
    (lo : 10^16*angle f i ≤ α) (hi : α ≤ 10^60*theta f i) :
    10^100*allowance f i (slope f i α) ≤ S.d i := by
  have p := stable mi h lo hi false
  have k : 0 < slope f i α := by rw [←slope_eq f mi false]; exact p.ps
  have a : slope f i α * (2*α) = angle f i := by
    rw [←slope_eq f mi false,p.identity,ratio]
  have x : 10^120 * (f.width i/slope f i α) ≤ S.d i := by
    rw [←mul_div_assoc,div_le_iff₀ k]
    apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 2) p.pos)
    rw [mul_assoc (S.d i),a,←full f mi]
    linarith only [mul_le_mul_of_nonneg_right (stable_width mi thin h) (tp f mi).le,
      mul_le_mul_of_nonneg_left hi (nw f mi),mul_nonneg (nw f mi) (tp f mi).le]
  unfold allowance
  linarith only [compressed f mi,x,S.positive_d _ mi]

end
end Voronoi.Pointer
