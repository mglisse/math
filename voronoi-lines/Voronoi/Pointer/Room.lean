import Voronoi.Pointer.Ends

/-!
# Capacity in the two scalar orders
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

theorem low_room (mi : i ∈ S.M) (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j)
    (w : Placed f .low b i t₁) (y : Placed f .low b j t₂)
    (l : t₁ + 2*10^6 * width f .low i ≤ t₂) :
    0 ≤ step f e b i j ∧ 10^6*width f .low i+width f .low j ≤ delta f e i j := by
  have t := Steering.later (X:=ball f e mi) (A:=later f e mj h)
    (B:=width f .low j) (h:=t₂) (w e) (by rw [later_pole]; exact y e)
    l (width_pos f mi _).le (width_pos f mj _).le
  rw [later_pole,later_turn] at t
  exact ⟨sub_nonneg.mpr t.1,t.2⟩

theorem middle_room (mi : i ∈ S.M) (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j)
    (z : Uses f .middle i) (w : Placed f .middle b i t₁) (y : Placed f .middle b j t₂)
    (l : t₁ ≤ t₂) : span f .middle j ≤ 2*distance f e i j := by
  have t := Steering.window (X:=ball f e mi) (A:=later f e mj h)
    (B:=width f .middle j) (h:=t₂) (w e) (by rw [later_pole]; exact y e) l
  rw [later_turn] at t
  have k : width f .middle j ≤ 2 * max (normed f i) (delta f e i j) := by
    linarith only [t,le_max_left (normed f i) (delta f e i j),le_max_right (normed f i) (delta f e i j),
      room_mid mi z,width_pos f mi .middle]
  rw [width,div_le_iff₀ (S.positive_r _ mj)] at k
  rw [distance]
  linarith only [k]

end
end Voronoi.Pointer
