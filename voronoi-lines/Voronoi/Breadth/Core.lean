import Voronoi.Breadth.Polar

/-!
# One occurrence in the core controls both line directions
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}

/-- The angular part of a turn. In the annulus argument radii on
different edges need never be compared. -/
structure Swing (c D r : ℝ) (N O : R3) (a b : ℝ) : Prop where
  move : c*D ≤ 4*r*‖N-O‖
  lo : c*‖N-O‖ ≤ a-b
  hi : a-b ≤ ‖N-O‖

theorem Turns.swing (h : Turns c D r R N O a b) : Swing c D r N O a b :=
  ⟨h.move,h.lo,h.hi⟩

theorem Pin.core (p : Setup c ε η J) (e : Pin S ε s D i x y z) (size : S.d i ≤ D)
    (turn : Swing c D (S.r i) (normal S i z) N a b)
    (small : 100*(a-b) ≤ c*c*c*L) (pos : 0 < L) :
    2*s ≤ c*S.r i*L ∧ ∀ u, u = x ∨ u = y → |inner ℝ (S.L u).u N| ≤ c*L := by
  have r := S.positive_r _ e.hit.mem
  have pc := p.pos
  have d := (S.positive_d _ e.hit.mem).trans_le size
  have t : 100*‖normal S i z-N‖ ≤ c*c*L := by
    apply le_of_mul_le_mul_left _ pc
    linarith only [turn.lo,small]
  have low : 10*D ≤ c*S.r i*L := by
    apply le_of_mul_le_mul_left _ pc
    linarith only [mul_le_mul_of_nonneg_left t r.le,turn.move,mul_pos pc d]
  refine ⟨?_,?_⟩
  · linarith only [low,e.small,mul_le_mul_of_nonneg_right (p.ec.trans p.cap) d.le,d]
  intro u hu
  have n : S.r i*‖normal S i z-normal S i u‖ ≤ D := by
    rw [same_station e.hit.mem,← dist_eq_norm]
    exact le_trans ((S.s.mark _ e.hit.mem).spread _ (e.hit.mem_of hu) _ e.mem) size
  have w := abs_real_inner_le_norm (S.L u).u (normal S i u-N)
  rw [(S.L u).unit,one_mul,inner_sub_right,normal_orth,zero_sub,abs_neg] at w
  have a₀ := norm_sub_le_norm_sub_add_norm_sub (normal S i u) (normal S i z) N
  rw [norm_sub_rev (normal S i u) (normal S i z)] at a₀
  have v : 100*‖normal S i z-N‖ ≤ c*L := by
    linarith only [mul_le_mul_of_nonneg_right p.sq pos.le,t]
  apply le_of_mul_le_mul_left _ r
  linarith only [mul_le_mul_of_nonneg_left w r.le,mul_le_mul_of_nonneg_left a₀ r.le,n,low,
    mul_le_mul_of_nonneg_left v r.le,d]

theorem Pin.clear (p : Setup c ε η J) (e : Pin S ε s D i x y z)
    (u : 0 < D)
    (low : c*D ≤ 4*S.r i*‖normal S i z-N‖) :
    s ≤ c*S.r i*‖normal S i z-N‖ := by
  have pc := p.pos
  linarith only [e.small,mul_le_mul_of_nonneg_left low pc.le,
    mul_le_mul_of_nonneg_right (p.small.trans p.cube) u.le,mul_pos p.pe u]

/-- A comparison on two visits of the same pair. A large turn at
the later visit can replace the radius comparison. Only the core
and annular visits of this pair will be used. -/
def Clearance (c s r R : ℝ) (X Y : R3) := r ≤ 2*R ∨ 2*s ≤ c*R*‖X-Y‖

open Polar

theorem Pin.usable (p : Setup c ε η J) (dir : Aligned S c) (high : 100*c ≤ δ)
    (unit : ‖N‖ = 1) (e : Pin S ε s D i x y z) (d : 0 < D)
    (e₀ : Pin S ε s E j x y z') (size : S.d j ≤ E)
    (a₀ : Swing c E (S.r j) (normal S j z') N a b)
    (small : 100*(a-b) ≤ c*c*c*‖normal S i z-N‖)
    (cap : ‖normal S i z-N‖ ≤ c) (pos : 0 < ‖normal S i z-N‖)
    (or₀ : c*D ≤ 4*S.r i*‖normal S i z-N‖ ∨
      Clearance c s (S.r j) (S.r i) (normal S j z') (normal S i z)) :
    Witness S N δ i x y ∧
    ‖normal S i z-N‖/10 ≤ β S N i ∧ β S N i ≤ 4*‖normal S i z-N‖ := by
  obtain ⟨q,u⟩ := e₀.core p size a₀ small pos
  refine e.polar p dir high unit pos cap ?_ u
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
end Voronoi.Breadth
