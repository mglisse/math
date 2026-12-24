import Voronoi.Pointer.Reading

/-!
# The two descriptions of a change of normal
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

def vector (f : Model S p) (e : Bool) (i : Finset S.label) :=
  (site f (!e) i).u - (site f e i).u

theorem norm_vector (f : Model S p) (e) (i) : ‖vector f e i‖ = f.sigma i :=
  (norm_sub_rev ..).trans (partner f i e)

theorem read_vector (f : Model S p) (e) (i) :
    inner ℝ (pole f e i) (vector f e i) = reading f e i := by
  rw [vector,inner_sub_right,real_inner_comm (site f e i).u (pole f e i)]
  have z : inner ℝ (site f e i).u (pole f e i) = 0 := normal_orth ..
  rw [z,sub_zero]
  rfl

theorem small (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    |reading f e i| ≤ f.sigma i := by
  have t := abs_real_inner_le_norm (pole f e i) (vector f e i)
  rwa [read_vector,norm_vector,show ‖pole f e i‖ = 1 from norm_normal mi (role f mi e),
    one_mul] at t

theorem other (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    ‖pole f e i-pole f (!e) i‖ = angle f i := by
  rw [angle,eq_div_iff (S.positive_r _ mi).ne',mul_comm]
  refine (Midpoints.along (f.roles.both mi e)).trans ?_
  cases e
  · rfl
  exact ShortPairs.length_comm ..

theorem bounded (mi : i ∈ S.M) (h : Bend.Big f i) : angle f i ≤ 2*f.sigma i :=
  (lower mi h false).trans (mul_le_mul_of_nonneg_left (small f mi false) (by norm_num))

theorem smaller (f : Model S p) (mi : i ∈ S.M) :
    10^100*angle f i ≤ normed f i := by
  have m : (10:ℝ)^100 * f.sigma i ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (by decide : 100 ≤ 300)) (f.ps mi).le).trans (spur f mi)
  rw [←mul f mi,←mul_assoc]
  exact mul_le_of_le_one_left (np f mi).le m

end
end Voronoi.Pointer
