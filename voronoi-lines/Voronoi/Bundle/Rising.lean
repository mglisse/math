import Voronoi.Bundle.Ratios
import Voronoi.Bundle.View

/-!
# Spreading angles at larger diameters
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

def levelCost (c : ℝ) := 50000+8*turnCost c

structure Rise (c δ K R : ℝ) : Prop where
  pd : 0 < δ
  pk : 0 < K
  one : 1 ≤ R
  step : levelCost c * chordRatio c ≤ c^2*R
  jump : 8*K*turnCost c*chordRatio c^2 ≤ c^2*R

theorem rise (p : 0 < c) (d : 0 < δ) (k : 0 < K) : ∃ R, Rise c δ K R := by
  let B := levelCost c*chordRatio c
  let A := 8*K*turnCost c*chordRatio c^2
  refine ⟨max 1 (max (B/c^2) (A/c^2)),d,k,le_max_left _ _,?_,?_⟩
  · rw [mul_comm (c^2),← div_le_iff₀ (pow_pos p 2)]
    exact le_max_of_le_right (le_max_left _ _)
  rw [mul_comm (c^2),← div_le_iff₀ (pow_pos p 2)]
  exact le_max_of_le_right (le_max_right _ _)

namespace Chord

variable (p : Chord S c θ h i x y) (t : Chord S c θ h j u v)
include p

theorem one_edge (z : Chord S c θ h j x y) :
    8*c^2*mass S i ≤ 50000*mass S j+4*h*‖view S i-view S j‖ := by
  linarith only [p.offset_pos,z.offset_le,drift _ _ (view S i) (view S j) p.left p.right]

include t

theorem early (s : Rise c δ K R) (a : close S c h x u) (b : close S c h y v)
    (cap : ‖view S i-view S j‖ ≤ 1) (f : Fine S c θ h i) (g : Fine S c θ h j)
    (o : R*S.d i ≤ S.d j) :
    levelCost c * mass S i ≤ c^2 * mass S j ∧ mass S i ≤ mass S j := by
  have l := p.forward t a b cap f g ((le_mul_of_one_le_left p.pd.le s.one).trans o)
  have e := turn_pos p.pc
  have k : 1 ≤ levelCost c := by unfold levelCost; linarith only [e]
  have z : levelCost c * mass S i ≤ c^2 * mass S j := by
    have r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l p.pd.le)
      (zero_le_one.trans k)
    unfold mass
    linarith only [r,mul_le_mul_of_nonneg_right s.step (mul_pos p.pd t.ap).le,
      mul_le_mul_of_nonneg_right o (mul_pos (pow_pos p.pc 2) t.ap).le]
  exact ⟨z,(le_mul_of_one_le_left p.ma.le k).trans (z.trans
    (mul_le_of_le_one_left t.ma.le (by simpa using pow_le_pow_left₀ p.pc.le p.cap 2)))⟩

omit t in
/-- Use the same edge on the first step to measure the angle. A
different edge from that step supplies one reference for the graph. -/
theorem between {a₁ a₂ : S.label} (z : Chord S c θ h k a₁ a₂)
    (q₀ : Chord S c θ h l x y)
    (h₁ : levelCost c*mass S l ≤ c^2*mass S i)
    (h₂ : levelCost c*mass S k ≤ c^2*mass S i)
    (change : h*‖view S l-view S k‖ ≤ turnCost c*(mass S l+mass S k)) :
    c^2*mass S i ≤ h*‖view S i-view S k‖ := by
  have v := p.one_edge q₀
  have g := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub (view S i) (view S k) (view S l)) p.ph.le
  rw [norm_sub_rev (view S k) (view S l)] at g
  unfold levelCost at h₁ h₂
  linarith only [v,g,change,h₁,h₂,z.ma,mul_pos (pow_pos p.pc 2) p.ma,
    mul_pos (turn_pos p.pc) (add_pos z.ma q₀.ma)]

theorem growth (s : Rise c δ K R)
    (lo : c^2*mass S j ≤ h*‖view S j-N‖)
    (hi : h*‖view S i-N‖ ≤ 2*turnCost c*mass S i)
    (l : aperture S i ≤ chordRatio c^2 * aperture S j) (o : R*S.d i ≤ S.d j) :
    4*K*‖view S i-N‖ ≤ ‖view S j-N‖ := by
  apply le_of_mul_le_mul_left _ p.ph
  unfold mass at lo hi
  linarith only [lo,mul_le_mul_of_nonneg_left hi s.pk.le,
    mul_le_mul_of_nonneg_left l (mul_pos (mul_pos s.pk (turn_pos p.pc)) p.pd).le,
    mul_le_mul_of_nonneg_right s.jump (mul_pos p.pd t.ap).le,
    mul_le_mul_of_nonneg_right o (mul_pos (pow_pos p.pc 2) t.ap).le]

end Chord

theorem Chord.seen (p : Chord S c θ h i x y) (d : 0 < δ)
    (near : ‖view S i-N‖ ≤ δ/2) (fit : 402*h ≤ δ*c^2*S.d i)
    (lo : c^2*mass S i ≤ h*‖view S i-N‖) : Seen S δ N i x y := by
  refine ⟨p.toPose,p.hit,near,?_⟩
  apply le_of_mul_le_mul_left _ p.ph
  unfold mass at lo
  linarith only [mul_le_mul_of_nonneg_left lo d.le,mul_le_mul_of_nonneg_right fit p.ap.le]

end
end Voronoi.Bundle
