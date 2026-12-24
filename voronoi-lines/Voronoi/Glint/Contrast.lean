import Voronoi.Glint.Shift

/-!
# Using the observation at a shared label
-/

namespace Voronoi.Glint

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
open Pointer Beacon

theorem shadow (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (u : f.R.atEnd e i = x) (v : f.R.atEnd e j = x)
    (hi : x ∈ i) (hj : x ∈ j) (a : Apart f i j) :
    Beacon.Shadow s.signed.frame (Voronoi.Watch.atMark mi hi) (Voronoi.Watch.atMark mj hj)
      (S.L (f.R.z i)) (S.d i) (f.height i) := by
  have g : S.Hit i x (f.R.z i) := u ▸ f.roles.long mi e
  have t := thick f mi e
  rw [u] at t
  have b := s.signed.caps
  refine ⟨ray g t,⟨b.direction i mi x hi,b.near i mi x hi⟩,
    ⟨b.direction j mj x hj,b.near j mj x hj⟩,?_⟩
  have r := far mi mj a e
  rw [pole,pole,u,v] at r
  change _ ≤ S.r i*‖normal S j x-normal S i x‖*f.height i
  rw [← measure f mi]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r (S.positive_r _ mi).le) (f.ph mi).le]

end
end Voronoi.Glint
