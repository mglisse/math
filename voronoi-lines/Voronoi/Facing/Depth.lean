import Voronoi.Facing.Ray

/-!
# The stronger first inequality in a local turn controls the tilt at the core
-/

namespace Voronoi.Facing

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

theorem tilt (p : Setup c ε η J) (e : Pin S ε s D i x y z) (size : S.d i ≤ D)
    (turn : Swing c D (S.r i) (normal S i z) N a b)
    (move : c*D/(4*S.r i) ≤ a-b)
    (small : 100*(a-b) ≤ c*c*c*L) (u : S.label) (hu : u = x ∨ u = y) :
    |inner ℝ (S.L u).u N| ≤ c*c*L := by
  have r := S.positive_r _ e.hit.mem
  have pc := p.pos
  have t : 100*‖normal S i z-N‖ ≤ c*c*L := by
    apply le_of_mul_le_mul_left _ pc
    linarith only [turn.lo,small]
  have low : 10*D ≤ c*c*S.r i*L := by
    apply le_of_mul_le_mul_left _ pc
    linarith only [mul_le_mul_of_nonneg_left small r.le,
      (div_le_iff₀ (by positivity : 0 < 4*S.r i)).mp move,
      mul_pos pc ((S.positive_d _ e.hit.mem).trans_le size)]
  have n : S.r i*‖normal S i z-normal S i u‖ ≤ D := by
    rw [same_station e.hit.mem,← dist_eq_norm]
    exact le_trans ((S.s.mark _ e.hit.mem).spread _ (e.hit.mem_of hu) _ e.mem) size
  have a₀ := norm_sub_le_norm_sub_add_norm_sub (normal S i u) (normal S i z) N
  rw [norm_sub_rev (normal S i u) (normal S i z)] at a₀
  have g := abs_real_inner_le_norm (S.L u).u (normal S i u-N)
  rw [(S.L u).unit,one_mul,inner_sub_right,normal_orth,zero_sub,abs_neg] at g
  apply le_of_mul_le_mul_left _ r
  linarith only [mul_le_mul_of_nonneg_left g r.le,mul_le_mul_of_nonneg_left a₀ r.le,n,low,
    mul_le_mul_of_nonneg_left t r.le,(S.positive_d _ e.hit.mem).trans_le size]

theorem advance (p : Setup c ε η J) (e : Pin S ε s D i x y z) (d : 0 < D)
    (e₀ : Pin S ε s E j x y z') (size : S.d j ≤ E)
    (a₀ : Swing c E (S.r j) (normal S j z') N a b)
    (small : 100*(a-b) ≤ c*c*c*‖normal S i z-N‖)
    (pos : 0 < ‖normal S i z-N‖)
    (or₀ : c*D ≤ 4*S.r i*‖normal S i z-N‖ ∨
      Clearance c s (S.r j) (S.r i) (normal S j z') (normal S i z)) :
    s ≤ c*S.r i*‖normal S i z-N‖ := by
  have q := (e₀.core p size a₀ small pos).1
  rcases or₀ with v|v
  · exact e.clear p d v
  rcases v with v|v
  · linarith only [q,mul_le_mul_of_nonneg_right v (mul_pos p.pos pos).le]
  have z₀ : ‖normal S j z'-N‖ ≤ ‖normal S i z-N‖ := by
    apply le_of_mul_le_mul_left _ p.pos
    linarith only [a₀.lo,small,mul_le_mul_of_nonneg_right (p.cube.trans p.sq) pos.le,
      mul_pos p.pos pos]
  have h : ‖normal S j z'-normal S i z‖ ≤ 2*‖normal S i z-N‖ := by
    linarith only [z₀,norm_sub_le_norm_sub_add_norm_sub (normal S j z') N (normal S i z),
      norm_sub_rev N (normal S i z)]
  linarith only [v,mul_le_mul_of_nonneg_left h (mul_pos p.pos (S.positive_r _ e.hit.mem)).le]

end
end Voronoi.Facing
