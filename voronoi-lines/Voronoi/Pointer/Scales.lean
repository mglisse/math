import Voronoi.Pointer.Pair

/-!
# Using the direction gap as a slope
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

def allowance (f : Model S p) (i : Finset S.label) (K : ℝ) :=
  f.len i + f.width i/K

def basic (f : Model S p) (i : Finset S.label) := allowance f i (f.sigma i)

theorem spur (f : Model S p) (mi : i ∈ S.M) : 10^300*f.sigma i ≤ 1 := by
  have r : 10^300 ≤ f.Q i ^ 101 := (f.power mi).trans
    ((pow_one _).symm.le.trans (pow_le_pow_right₀ (f.one mi) (by decide)))
  exact (mul_le_mul_of_nonneg_right r (f.ps mi).le).trans (f.slope mi).le

theorem size (f : Model S p) (mi : i ∈ S.M) : 10^300*f.len i ≤ S.d i :=
  (mul_le_mul_of_nonneg_left (f.origin mi) (by norm_num)).trans (f.fine mi)

theorem scale (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    Steering.Scale (ball f e mi) (site f (!e) i) (f.width i) (f.sigma i) :=
  ⟨(pair f mi e).tie,(gap f mi e).symm ▸ f.pl mi,wd f mi e,f.ps mi,(partner f i e).le,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (by decide : 16 ≤ 300)) (f.ps mi).le).trans (spur f mi)⟩

theorem measure (f : Model S p) (mi : i ∈ S.M) (e : Bool) (K : ℝ) :
    Steering.length (ball f e mi) (site f (!e) i) (f.width i) K = allowance f i K := by
  rw [Steering.length,gap,allowance]

theorem room (f : Model S p) (mi : i ∈ S.M) : f.len i ≤ basic f i :=
  le_add_of_nonneg_right (div_nonneg (nw f mi) (f.ps mi).le)

theorem positive (f : Model S p) (mi : i ∈ S.M) : 0 < basic f i :=
  (f.pl mi).trans_le (room f mi)

end
end Voronoi.Pointer
