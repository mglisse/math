import Voronoi.Encounter.Result

/-!
# A stable test up to a fixed multiple of angular accuracy
-/

namespace Voronoi.Encounter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}
open Voyage

theorem span (f : Model S p) (mi : i ∈ S.M) :
    10^16 * Pointer.angle f i ≤ theta f i := by
  rw [Pointer.angle,theta,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (S.positive_r _ mi).le
  linarith only [compressed f mi,Beam.late f mi,S.positive_d _ mi]

theorem large (f : Model S p) (mi : i ∈ S.M) :
    10^16 * Pointer.angle f i ≤ 10^60 * theta f i := by
  linarith only [span f mi,Pointer.tp f mi]

theorem stable_short (c : Batch.Data f I .stable n) (x : Setting f I .stable b ε)
    (mi : i ∈ I) (mj : j ∈ I) (a : f.R.atEnd e i = f.R.atEnd e j)
    (l : delta f e i j ≤ 10^60 * theta f i)
    (r : S.d i + dist (point f e j) (point f e i) ≤ S.r j * width f .middle i) :
    Short f e i j (orient ε e) := by
  have t := large f (c.mem mi)
  have v := c.here _ mi
  have w := Pointer.accurate x c.mem mi (c.mem mj) a v t le_rfl
    (by linarith only [l,tp f (c.mem mi)]) (hard:=False) (by simp)
  apply short (c.mem mi) w (stable_cost (c.mem mi) (c.thin _ mi) v t le_rfl)
  apply r.trans
  apply mul_le_mul_of_nonneg_left _ (S.positive_r _ (c.mem mj)).le
  linarith only [contract f (by decide : Zone.middle ≠ .stable) (c.mem mi),
    width_pos f (c.mem mi) .middle]

end
end Voronoi.Encounter
