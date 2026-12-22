import Voronoi.FixedWidth.Magnitude

/-!
# Combining the large turn from a path with the sign at its endpoint
-/

namespace Voronoi.FixedWidth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {e a : ℝ} {M₀ N₀ U₀ Z₀ F₀ V₀ : R3}

open Paths (Contact Span aim dir loc Route valid energy)
variable {C₀ : Finset (Contact S)} {p₀ p₁ p₂ : Contact S}

structure Loan (S : Sample R3 χ) (i : Finset S.label) (x : S.label) (H e ε : ℝ) : Prop where
  pos : 0 < H
  le : H ≤ S.d i
  width : ∀ a ∈ i, ∀ b ∈ i, ‖(S.L a).residual (S.Q i b)‖ ≤ 2*H
  short : 1000000*S.d i ≤ e
  mem : i ∈ S.M
  left : x ∈ i
  start : ∃ C q, Route S C q (H/e) (ε/2) ∧ (i,x) ∈ C ∧
    200*e ≤ S.d q.1 ∧
    (∀ u ∈ q.1, ‖Height.h (dir S q) (S.Q q.1 u-loc S q)‖ ≤ H/e*S.d q.1) ∧
    ∀ v ∈ i, (i,v) ∈ C

namespace Loan
variable (h : Loan S i x H e ε)
include h

theorem pe : 0 < e := by linarith only [h.short,S.positive_d _ h.mem]

theorem attach (p : Setup c ε η J) (a : j ∈ S.M) (b : y ∈ j)
    (near : 2*‖S.Q j y-S.Q i x‖ ≤ ε*e)
    (v : u ∈ i) (across : 2*‖Height.h (S.L u).u (S.Q j y-S.Q i x)‖ ≤ ε*H)
    (gap : 2000*S.r i ≤ S.r j) :
    e^2 ≤ S.r i*(H*‖normal S i x-normal S j y‖) := by
  obtain ⟨C,q,r,m,d,w,g⟩ := h.start
  have t := r.span _ m
  have l : Span S C (H/e) (ε/2*S.d q.1) (S.Q i x) (S.Q j y) := by
    refine Span.project (p₀:=(i,u)) (g _ v) ?_ ?_
    · linarith only [near,mul_le_mul_of_nonneg_left d p.pe.le,mul_pos p.pe h.pe]
    have z := mul_le_mul_of_nonneg_left d (mul_pos (div_pos h.pos h.pe) p.pe).le
    change ‖Height.h (S.L u).u (S.Q j y-S.Q i x)‖ ≤ _
    have f := congrArg (·*ε) (div_mul_cancel₀ H h.pe.ne')
    linarith only [f,z,across,mul_pos p.pe h.pos]
  have span := t.add l
  rw [← add_mul,add_halves] at span
  have f : S.d q.1 ≤ 200*(H/e)*S.r i*‖normal S i x-normal S j y‖ :=
    magnitude r p (div_pos h.pos h.pe) (half_le_self p.pe.le) w m (p₂:=(j,y))
      ⟨a,b⟩ (span.enlarge (subset_insert ..)) gap
  have z : e ≤ H/e*S.r i*‖normal S i x-normal S j y‖ := by linarith only [f,d]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ h.pe] at z
  linarith only [z]

theorem turn (p : Setup c ε η J) (high : 2000 ≤ J) (a : j ∈ S.M) (b : y ∈ j)
    (probe : Probe S i x H V) (near : 2*‖S.Q j y-S.Q i x‖ ≤ ε*e)
    (v : u ∈ i) (across : 2*‖Height.h (S.L u).u (S.Q j y-S.Q i x)‖ ≤ ε*H)
    (cap : ‖normal S i x-normal S j y‖ ≤ 1/100)
    (test : Scales.Trigger J c (e^2/H/2) (S.r i) (S.r j) ‖normal S i x-normal S j y‖) :
    e^2/H ≤ S.r i*‖normal S i x-normal S j y‖ ∧
      ‖normal S i x-normal S j y‖ ≤ 4 * inner ℝ (look S i x V) (normal S i x-normal S j y) := by
  let z := ‖normal S i x-normal S j y‖
  have f : e^2 ≤ S.r i*(H*z) ∧ e^2 ≤ S.r j*(H*z) := by
    rcases test with l|⟨g,t⟩
    · have r : 2000*S.r i ≤ S.r j :=
        (mul_le_mul_of_nonneg_right high (S.positive_r _ h.mem).le).trans l
      have m := h.attach p a b near v across r
      exact ⟨m,m.trans (mul_le_mul_of_nonneg_right (by linarith only [r,S.positive_r _ h.mem])
        (mul_nonneg h.pos.le (norm_nonneg _)))⟩
    have d (r : ℝ) (pr : 0 < r) (s : e^2/H/2 ≤ c*r*z) : e^2 ≤ r*(H*z) := by
      have w : e^2/H ≤ r*z := by
        have nz := mul_nonneg pr.le (show 0 ≤ z from norm_nonneg _)
        linarith only [s,mul_le_mul_of_nonneg_right p.tiny nz,nz]
      exact ((div_le_iff₀ h.pos).mp w).trans_eq (by ring)
    exact ⟨d _ (S.positive_r _ h.mem) g,d _ (S.positive_r _ a) t⟩
  have small : 1000000*ε ≤ 1 := p.small.trans (p.cube.trans (p.sq.trans p.cap))
  refine ⟨(div_le_iff₀ h.pos).mpr (f.1.trans_eq (by unfold z; ring)),?_⟩
  have m : Match S i j x y H e := by
    refine ⟨⟨h.mem,a,h.left,b,h.pos,h.le,h.width,h.short,?_,f.1,f.2⟩,u,v,?_⟩
    · linarith only [near,mul_le_mul_of_nonneg_right small h.pe.le,h.pe]
    linarith only [across,mul_le_mul_of_nonneg_right small h.pos.le,h.pos]
  exact m.sign probe cap

end Loan

end
end Voronoi.FixedWidth
