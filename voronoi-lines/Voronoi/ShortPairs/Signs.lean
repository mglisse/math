import Voronoi.ShortPairs.Width
import Voronoi.ShortPairs.Return

/-!
# Opposite signs from the same point on the moving line
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths

/-- A return with the earlier moving foot close to the later fixed foot
also gives an upper bound on the turn in a common cap. -/
theorem return_upper (e : S.Hit i x y) (f : S.Hit j x y)
    (u : angle S i j x ≤ 1) (t : 0 < ‖side S i x y‖)
    (w : 20*‖S.Q i y-S.Q j x‖ ≤ length S j x y) :
    ‖side S i x y‖*angle S i j x ≤
      64*(length S i x y * rate S i x y + length S j x y * rate S j x y) := by
  have b := Returns.bearing e.mem f.mem e.left f.left u (S.Q i y) t
    (by change ‖side S i x y‖/3 ≤ ‖side S i x y‖; linarith only [t])
  have k := mul_pos (length_pos e) (rate_pos e)
  have v := mul_pos (length_pos f) (rate_pos f)
  have h := other_sign f w
  have a : 0 ≤ inner ℝ (side S i x y) (normal S i x) := by linarith only [k,own_sign e]
  have d : inner ℝ (side S i x y) (normal S j x) ≤ 0 := by linarith only [v,h.1]
  unfold side at a d
  rw [abs_of_nonneg a,abs_of_nonpos d] at b
  unfold angle
  have own₀ := own_sign e
  unfold side at own₀ h b ⊢
  linarith only [b,own₀,h.2,k,v]

namespace Pin

variable (f : Pin S a K O i x y) (g : Pin S a K O j x y)
variable (p : Setup S a t K)
include f g

omit g in
theorem own :
    2*inner ℝ (side S i x y) (normal S i x) = length S i x y * rate S i x y := own_sign f.hit

theorem opposite (big : 100*length S i x y ≤ length S j x y) :
    4*inner ℝ (side S i x y) (normal S j x) ≤ -(length S j x y * rate S j x y) ∧
    -(4*length S j x y * rate S j x y) ≤ 2*inner ℝ (side S i x y) (normal S j x) := other_sign g.hit (f.cross g big)

theorem turns_low (big : 100*length S i x y ≤ length S j x y) :
    length S j x y * rate S j x y ≤ 4*‖side S i x y‖*angle S i j x :=
  return_turn f.hit g.hit (f.cross g big)

include p in
theorem turns_high (big : 100*length S i x y ≤ length S j x y) :
    ‖side S i x y‖*angle S i j x ≤
      64*(length S i x y * rate S i x y + length S j x y * rate S j x y) :=
  return_upper f.hit g.hit (p.normals _ f.hit.mem _ f.hit.left _ g.hit.mem _ g.hit.left)
    (f.spread p) (f.cross g big)

end Pin

end
end Voronoi.ShortPairs
