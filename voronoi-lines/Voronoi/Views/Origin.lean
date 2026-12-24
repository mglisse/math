import Voronoi.Views.Annulus

/-!
# Using an earlier short chord to locate the contacts or to pay for a cylinder
-/

namespace Voronoi.Views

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

/-- The angular test only needs both current contacts close to the
origin at the transverse scale. The earlier label need only supply
an upper bound for its station in units of its own pressure. -/
theorem origin (f : Interior.Seen S i j x y)
    (turn : t j < 100000*S.r j*angle S i j x)
    (small : 400000*S.r j*‖normal S j x-N‖ ≤ t j)
    (more : S.r j ≤ S.r i) (nonneg : 0 ≤ A)
    (first : 10^9*A*(‖S.Q j x-O‖ + length S j x y) ≤ t j)
    (narrow : 128*A*size S i x y ≤ length S i x y) :
    A*(‖S.Q i x-O‖+length S i x y) ≤ S.r i*‖normal S i x-N‖ := by
  obtain ⟨p,g,_⟩ := gap f.sight.mem turn small
  have r := S.positive_r _ f.anchor.mem
  have q := S.positive_r _ f.sight.mem
  have u := length_pos f.anchor
  have v := length_pos f.sight
  have h : 0 ≤ angle S i j x := norm_nonneg _
  have bound : 100*A*(‖S.Q j x-O‖+length S j x y+length S i x y) ≤
      S.r i*‖normal S i x-N‖ := by
    apply le_of_mul_le_mul_left _ q
    linarith only [mul_le_mul_of_nonneg_left (first.trans p.le) r.le,
      mul_le_mul_of_nonneg_left (lengths_other f) nonneg,
      mul_le_mul_of_nonneg_right more (mul_nonneg nonneg (norm_nonneg (S.Q j x-O))),
      mul_le_mul_of_nonneg_right more (mul_nonneg nonneg v.le),
      mul_nonneg r.le (mul_nonneg nonneg v.le),
      mul_nonneg r.le (mul_nonneg nonneg (norm_nonneg (S.Q j x-O)))]
  have move : 4*A*‖S.Q j x-S.Q i x‖ ≤
      64*A*(length S i x y+length S j x y) + S.r i*‖normal S i x-N‖ := by
    apply le_of_mul_le_mul_right _ u
    linarith only [mul_le_mul_of_nonneg_left f.move nonneg,
      mul_le_mul_of_nonneg_right narrow (mul_nonneg r.le h),
      mul_le_mul_of_nonneg_right g (mul_pos r u).le]
  have z := norm_sub_le_norm_sub_add_norm_sub (S.Q i x) (S.Q j x) O
  rw [norm_sub_rev (S.Q i x) (S.Q j x)] at z
  linarith only [mul_le_mul_of_nonneg_left z nonneg,bound,move,
    mul_nonneg nonneg u.le,mul_nonneg nonneg v.le,
    mul_nonneg nonneg (norm_nonneg (S.Q j x-O))]

/-- At fixed S, use the short chord at the first contact in the
cylinder test for the second one. No bound on the ratio r_i/r_j. -/
theorem cylinder (f : Interior.Seen S i j x y)
    (turn : t j < 100000*S.r j*angle S i j x)
    (small : 400000*S.r j*‖normal S j x-N‖ ≤ t j)
    (more : S.r j ≤ S.r i) (pos : 0 ≤ t j)
    (nonneg : 0 ≤ A) (scale : 0 ≤ s)
    (earlier : 12*10^10*A*s*length S j x y ≤ (t j)^2) :
    A*s*length S i x y ≤ (S.r i*‖normal S i x-N‖)^2 := by
  have p := (gap f.sight.mem turn small).1
  have r := S.positive_r _ f.anchor.mem
  have q := S.positive_r _ f.sight.mem
  have h : 0 ≤ A*s := mul_nonneg nonneg scale
  have v := pow_le_pow_left₀ pos p.le 2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos q)
  linarith only [mul_le_mul_of_nonneg_left (lengths_other f) (mul_nonneg r.le h),
    mul_le_mul_of_nonneg_left (earlier.trans v) (sq_nonneg (S.r i)),
    mul_le_mul_of_nonneg_right more
       (mul_nonneg q.le (mul_nonneg h (length_pos f.anchor).le))]

end
end Voronoi.Views
