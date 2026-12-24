import Voronoi.Soft.Meet

/-!
# The radius comparison when the short pair itself repeats
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

namespace Meet
variable (p : Meet S a K s i j x u u)
include p

theorem repeated (l : S.r i ≤ S.r j) :
    error S j x u s ≤ 3*error S i x u s + angle S i j x/10000 := by
  have b := p.left
  have h := p.right
  have t := p.symm
  have d := t.left.nearby t.bound t.shift
  have same : Chords.slope S x u = ‖(S.L x).u-(S.L u).u‖ := norm_sub_rev _ _
  have g : rate S j x u ≤ rate S i x u + Chords.slope S x u*angle S i j x +
      size S j x u / S.r j := by
    have q := (slope_size h.hit.mem x u).2
    have z := gap_slope S j i x u
    rw [ShortPairs.angle,norm_sub_rev (normal S j x),← ShortPairs.angle,← same] at z
    have w : slope S i x u ≤ rate S i x u := by
      apply le_of_mul_le_mul_left _ b.pr
      rw [rate_mul b.hit]
      exact (slope_size b.hit.mem x u).1
    apply le_of_mul_le_mul_left _ h.pr
    rw [rate_mul h.hit,mul_add,mul_div_cancel₀ _ h.pr.ne']
    exact q.trans (add_le_add (mul_le_mul_of_nonneg_left (z.trans (add_le_add w le_rfl)) h.pr.le)
      le_rfl)
  have f : s*rate S i x u ≤ 2*size S j x u*error S i x u s := by
    have v := mul_le_mul_of_nonneg_right d ((div_pos p.ps b.pr).le.trans (b.floor p.ps.le))
    rw [error,mul_div_cancel₀ _ b.wide.ne'] at v
    exact v
  have a : s/S.r j ≤ error S i x u s :=
    (div_le_div_of_nonneg_left p.ps.le b.pr l).trans (b.floor p.ps.le)
  have z := mul_le_mul_of_nonneg_right (h.pin t.bound p.ps.le)
    (show 0 ≤ angle S i j x from norm_nonneg _)
  have v := mul_le_mul_of_nonneg_left g p.ps.le
  rw [mul_add,mul_div_left_comm] at v
  conv_lhs => unfold error
  rw [div_le_iff₀ h.wide]
  linarith only [v,z,f,mul_le_mul_of_nonneg_left a h.wide.le]

theorem tight (l : S.r i ≤ S.r j) :
    angle S i j x ≤ 1000*error S i x u s := by
  have h := (div_pos p.ps p.left.pr).le.trans (p.left.floor p.ps.le)
  linarith only [p.turn,p.repeated l,h]

end Meet

theorem Meet.small_error (p : Meet S a K s i j x u v) :
    S.r i*(a i*S.d i)*error S i x u s ≤ K*s*S.d i := by
  have b := p.left
  rw [error,← mul_div_assoc,div_le_iff₀ b.wide]
  have z := mul_le_mul_of_nonneg_right b.width (mul_pos p.ps b.pd).le
  have v := congrArg (fun w => a i*s*S.d i*w) (rate_mul b.hit)
  dsimp only at v
  linarith only [z,v]

namespace Meet
variable (p : Meet S a K s i j x u u)
include p

theorem radius_short (b : Measurements S a t) : S.r j < 64*S.r i := by
  by_contra! h
  have r := p.left.pr
  have d := p.left.pd
  have l : S.r i ≤ S.r j := by linarith only [h,r]
  obtain ⟨y,e,f⟩ := Travel.distant p.left.hit.mem x
  have g : ‖S.Q i x-S.Q j x‖ ≤ ‖S.Q i y-S.Q i x‖ := by
    linarith only [p.shift,p.first,f,p.ps,mul_le_mul_of_nonneg_right p.left.big p.ps.le]
  have z := ShortPairs.lower p.left.hit.mem p.right.hit.mem p.left.hit.left p.right.hit.left e g h
  have v : ‖side S i x y‖ ≤ a i*S.d i := (b.band _ p.left.hit.mem).2 _ p.left.hit.left _ e
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v r.le)
    (show 0 ≤ angle S i j x from norm_nonneg _)
  have t₀ := mul_le_mul_of_nonneg_left (p.tight l) (mul_pos r (mul_pos p.left.pa d)).le
  rw [← ShortPairs.angle] at z
  linarith only [pow_le_pow_left₀ d.le f 2,z,c,t₀,p.small_error,
    mul_le_mul_of_nonneg_right p.first d.le,sq_pos_of_pos d]

end Meet

end
end Voronoi.Soft
