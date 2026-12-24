import Voronoi.Beam.Ratio

/-!
# The contribution of the two ends to the midpoint identity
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

theorem late (f : Model S p) (m : i ∈ S.M) : 10^12*S.d i ≤ f.t i := by
  rw [←f.time m]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 12 ≤ 300)).trans (f.power m))
    (S.positive_d _ m).le

theorem ends (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x) :
    10^8*S.r i*S.r j*(angle S i j x+angle S i j y) ≤ S.r j*f.t i+S.r i*f.t j := by
  have v : angle S i j y ≤ ‖normal S i x-normal S i y‖ + angle S i j x +
      ‖normal S j x-normal S j y‖ := by
    unfold ShortPairs.angle
    linarith only [norm_sub_le_norm_sub_add_norm_sub (normal S i y) (normal S i x) (normal S j y),
      norm_sub_rev (normal S i y) (normal S i x),
      norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j x) (normal S j y)]
  have r := S.positive_r _ b.hit.mem
  have q := S.positive_r _ d.hit.mem
  have h := mul_le_mul_of_nonneg_left v (mul_pos r q).le
  have l := mul_le_mul_of_nonneg_left ((Midpoints.along b.hit).trans_le (upper f b)) q.le
  have g := mul_le_mul_of_nonneg_left ((Midpoints.along d.hit).trans_le (upper f d)) r.le
  unfold Calm at a
  linarith only [a,h,l,g,mul_le_mul_of_nonneg_left (late f b.hit.mem) q.le,
    mul_le_mul_of_nonneg_left (late f d.hit.mem) r.le,mul_pos q (f.pt b.hit.mem),
    mul_pos r (f.pt d.hit.mem)]

theorem prices (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x)
    (h : f.height i ≤ f.height j) :
    (S.r j*f.t i+S.r i*f.t j)*f.height i ≤ 10*S.r i*(S.d i+S.d j)*S.d j := by
  have r := S.positive_r _ b.hit.mem
  have v := mul_le_mul_of_nonneg_left h (mul_pos r (f.pt d.hit.mem)).le
  rw [add_mul,mul_assoc (S.r j),Dial.identity f b.hit.mem]
  rw [mul_assoc (S.r i),mul_assoc (S.r i) _ (f.height j),Dial.identity f d.hit.mem] at v
  linarith only [mul_le_mul_of_nonneg_right (ratio b d a) (S.positive_d _ b.hit.mem).le,
    v,mul_pos r (sq_pos_of_pos (S.positive_d _ d.hit.mem))]

theorem axial_error (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x)
    (h : f.height i ≤ f.height j) :
    10^7*|inner ℝ (S.Q j y-S.Q j x) (motion S i j x y)| ≤ (S.d i+S.d j)*S.d j := by
  have r := S.positive_r _ b.hit.mem
  apply le_of_mul_le_mul_left _ r
  linarith only [prices b d a h,mul_le_mul_of_nonneg_right (ends b d a) (f.ph b.hit.mem).le,
    mul_le_mul_of_nonneg_left (Midpoints.projected b.hit d.hit (off f b)) r.le]

end
end Voronoi.Beam
