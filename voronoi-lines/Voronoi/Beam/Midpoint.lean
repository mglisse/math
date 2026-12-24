import Voronoi.Beam.Pressure

/-!
# A uniform bound on the displacement of the midpoint
-/

namespace Voronoi.Beam

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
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
open Midpoints (motion)

theorem ordered (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x)
    (h : f.height i ≤ f.height j) :
    1000*‖motion S i j x y‖ ≤ S.d i+S.d j := by
  have t := thin f b.hit.mem
  have v := thin f d.hit.mem
  have l := S.positive_d _ b.hit.mem
  have r := S.positive_d _ d.hit.mem
  have u : 2*‖Height.h (S.L x).u (S.Q j y-S.Q j x)‖ ≤ ‖S.Q j y-S.Q j x‖ := by
    have z : ‖Height.h (S.L x).u (S.Q j y-S.Q j x)‖ ≤ f.height j :=
      f.measured.across d.hit.mem d.hit.left d.hit.right
    rw [←length]
    linarith only [z,d.span,v,r]
  have z := Midpoints.projection (S.L x).unit u (motion S i j x y)
  rw [←length] at z
  have w : 10^12*‖Height.h (S.L x).u (motion S i j x y)‖ ≤ S.d i+S.d j := by
    have y₀ : ‖side S i x y‖ ≤ f.height i := (le_max_left ..).trans (off f b)
    have y₁ : ‖side S j x y‖ ≤ f.height j := (le_max_left ..).trans (off f d)
    linarith only [t,v,Midpoints.transverse S i j x y,y₀,y₁]
  apply le_of_mul_le_mul_right _ (length_pos d.hit)
  linarith only [axial_error b d a h,z,mul_le_mul_of_nonneg_right w (length_pos d.hit).le,
    mul_le_mul_of_nonneg_left d.span (add_pos l r).le,mul_pos (add_pos l r) (length_pos d.hit)]

/-- The order on the heights decides which transverse projection
of the chord to use. It need not agree with the order on radii. -/
theorem midpoint (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x) :
    1000*‖motion S i j x y‖ ≤ S.d i+S.d j := by
  rcases le_total (f.height i) (f.height j) with h|h
  · exact ordered b d a h
  have v := ordered d b a.symm h
  unfold Midpoints.motion at v ⊢
  rwa [norm_sub_rev,add_comm (S.d j)] at v

end
end Voronoi.Beam
