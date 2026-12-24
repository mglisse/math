import Voronoi.Pointer.Aim

/-!
# Widths and times used by the scalar orders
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

def span (f : Model S p) (zone : Zone) (i : Finset S.label) :=
  match zone with
  | .low => Bend.reach f i 955
  | .middle => Bend.reach f i 540
  | .stable => f.t i

def width (f : Model S p) (zone : Zone) (i : Finset S.label) :=
  span f zone i / S.r i

def Placed (f : Model S p) (zone : Zone) (b : Frame R3)
    (i : Finset S.label) (t : ℝ) :=
  ∀ e, Steering.Window b (pole f e i) t (width f zone i)

theorem span_pos (f : Model S p) (mi : i ∈ S.M) (o : Zone) : 0 < span f o i := by
  cases o
  · exact Bend.pos ..
  · exact Bend.pos ..
  exact f.pt mi

theorem width_pos (f : Model S p) (mi : i ∈ S.M) (o : Zone) : 0 < width f o i :=
  div_pos (span_pos f mi o) (S.positive_r _ mi)

theorem room_low (mi : i ∈ S.M) (x : Uses f .low i) :
    10^100*normed f i ≤ width f .low i := by
  rw [normed,width,←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left x.1 (by norm_num :
    (0:ℝ) ≤ 10^100)).trans (Bend.gap f mi (by decide : (950:ℤ) < 955))) (S.positive_r _ mi).le

theorem room_mid (mi : i ∈ S.M) (x : Uses f .middle i) :
    10^100*width f .middle i ≤ normed f i := by
  rw [normed,width,←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((Bend.gap f mi
    (by decide : (540:ℤ) < 950)).trans x.1) (S.positive_r _ mi).le

theorem mid_size (mi : i ∈ S.M) (x : Uses f .middle i) (e : Bool) :
    10^8 * Steering.gap (site f e i) (site f (!e) i) * width f .middle i ≤
      Steering.rate (ball f e mi) (site f (!e) i) := by
  rw [partner,ratio,←mul f mi,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [room_mid mi x,width_pos f mi .middle])
    (f.ps mi).le

end
end Voronoi.Pointer
