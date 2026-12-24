import Voronoi.Pointer.Drift

/-!
# The available distance for middle readings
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

def distance (f : Model S p) (e : Bool) (i j : Finset S.label) :=
  S.r j * max (normed f i) (delta f e i j)

theorem reaches (mi : i ∈ S.M) (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) :
    distance f e i j ≤ Steering.reach (ball f e mi) (later f e mj h)
      (site f (!e) i) (f.sigma i) := by
  have v := Steering.horizon (ball f e mi) (later f e mj h) (site f (!e) i) (f.ps mi)
  rw [ratio,←mul f mi,mul_div_cancel_left₀ _ (f.ps mi).ne'] at v
  have t := Steering.travel (ball f e mi) (later f e mj h) (site f (!e) i) (f.ps mi)
  rw [later_turn] at t
  rw [distance,mul_max_of_nonneg _ _ (S.positive_r _ mj).le]
  exact max_le v t

theorem middle_dir (x : Setting f I .middle b ε) (sub : I ⊆ S.M) (a : i ∈ I)
    (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) (z : Uses f .middle i)
    (w : Placed f .middle b i t₁) (y : Placed f .middle b j t₂) (l : t₁ ≤ t₂) :
    Steering.Directed (ball f e (sub a)) (later f e mj h)
      (site f (!e) i) (f.sigma i) (orient ε e) := by
  rw [←partner f i e]
  apply Steering.scalar (cap f (sub a) _ x.caps) (later_cap mj h x.caps)
    (b:=width f .middle i) (B:=width f .middle j) _ _ l (width_pos f mj _).le
    (sharper f (sub a) e) (unit x.sign e) _ (x.chosen sub a e) (mid_size (sub a) z e)
  · exact w e
  · rw [later_pole]
    exact y e
  rw [ratio]
  exact x.reads (by decide) i a e

end
end Voronoi.Pointer
