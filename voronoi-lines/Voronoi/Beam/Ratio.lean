import Voronoi.Beam.Long

/-!
# Recovering the diameter to radius ratio from a normal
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

def reading (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  |inner ℝ (S.L y).u (normal S i x)|

theorem measure (b : Long f i x y) :
    S.d i ≤ 3*S.r i*reading S i x y ∧ S.r i*reading S i x y ≤ S.d i := by
  have v : |inner ℝ (S.L y).u (S.Q i y-S.Q i x)| = S.r i*reading S i x y := by
    rw [←Midpoints.chord_vector b.hit.mem,real_inner_smul_right,inner_sub_right,
      normal_orth,sub_zero,abs_mul,abs_of_pos (S.positive_r _ b.hit.mem)]
    rfl
  have g := abs_real_inner_le_norm (S.L y).u (S.Q i y-S.Q i x)
  rw [(S.L y).unit,one_mul,v,←length] at g
  exact ⟨by rw [mul_assoc,←v]; exact axial f b,g.trans (upper f b)⟩

theorem change (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    reading S i x y - reading S j x y ≤ Bundle.gap (S.L x).u (S.L y).u * angle S i j x := by
  have h : inner ℝ (S.L x).u (normal S i x-normal S j x) = 0 := by
    rw [inner_sub_right,normal_orth,normal_orth,sub_zero]
  have z := Midpoints.gap_dot (V:=(S.L y).u) h
  rw [inner_sub_right] at z
  exact (abs_sub_abs_le_abs_sub _ _).trans z

theorem ratio (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x) :
    S.r j*S.d i ≤ 10*S.r i*S.d j := by
  have r := S.positive_r _ b.hit.mem
  have q := S.positive_r _ d.hit.mem
  have w := mul_le_mul_of_nonneg_left a (Bundle.gap_nonneg (S.L x).u (S.L y).u)
  have z := mul_le_mul_of_nonneg_left (change S i j x y) (mul_pos r q).le
  linarith only [mul_le_mul_of_nonneg_left (measure b).1 q.le,
    mul_le_mul_of_nonneg_left (measure d).2 r.le,z,w,
    mul_le_mul_of_nonneg_left (turn f b) q.le,mul_le_mul_of_nonneg_left (turn f d) r.le,
    mul_pos r (S.positive_d _ d.hit.mem)]

end
end Voronoi.Beam
