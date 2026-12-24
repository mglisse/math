import Voronoi.Offsets.Order

/-!
# The pressure jump within a group of close contacts
-/

namespace Voronoi.Offsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

/-- No hypothesis on the new quotient other than its definition.
The new length divided by its direction gap clears the old pressure. -/
theorem jump (f : S.Hit i x y) (g : S.Hit j x y)
    (narrow : Chords.slope S x y ≤ 1) (cap : angle S i j x ≤ 1)
    (l : 2000*length S i x y ≤ Chords.slope S x y * t i)
    (h : length S j x y ≤ Chords.slope S x y * B)
    (sign : Strides.Predicts S b t i x e)
    (shift : 10*‖S.Q j x-S.Q i x‖ ≤ S.d i)
    (later : 10^6 * S.r i ≤ S.r j) :
    Turn S i j x (Angular.axes b e) (t i) ∧ S.r j * t i ≤ 2000*S.r i*B := by
  have v := sign.close f.mem f.left _ g.mem g.left shift (.inl (by linarith only [later]))
  have q := S.positive_r _ g.mem
  have p := S.positive_r _ f.mem
  have r := Echoes.readings (A:=t i/2000) f g narrow cap (by linarith only [l]) h
  have s := pos_of_mul_pos_right ((length_pos g).trans_le h) (Chords.slope_nonneg S x y)
  refine ⟨v,?_⟩
  unfold angle at r
  linarith only [r,mul_le_mul_of_nonneg_left v.amount q.le,mul_pos p s]

theorem pressure_step (p : 0 < T) (q : 0 < r) (s : 10^16*r ≤ R)
    (u : R*T ≤ 2000*r*B) :
    10^12*T ≤ B := by
  apply le_of_mul_le_mul_left _ q
  linarith only [u,mul_le_mul_of_nonneg_right s p.le,mul_pos p q]

end
end Voronoi.Offsets
