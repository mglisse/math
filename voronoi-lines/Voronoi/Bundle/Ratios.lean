import Voronoi.Bundle.Turn

/-!
# Comparison of apertures in a fixed stretched band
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

def chordCost (c : ℝ) := 50000+4*turnCost c
def chordRatio (c : ℝ) := (8*chordCost c+500)/c^2

theorem chordCost_pos (p : 0 < c) : 0 < chordCost c := by
  unfold chordCost
  have := turn_pos p
  positivity

theorem chordRatio_ge (p : 0 < c) (k : c ≤ 1) : 1 ≤ chordRatio c := by
  rw [chordRatio,le_div_iff₀ (by positivity)]
  linarith only [chordCost_pos p,pow_le_pow_left₀ p.le k 2]

def Fine (S : Sample R3 χ) (c θ h : ℝ) (i : Finset S.label) :=
  2*θ*turnCost c*S.d i ≤ c*h

namespace Chord
variable (p : Chord S c θ h i x y) (t : Chord S c θ h j u v)
include p

theorem angles (j : Finset S.label) :
    2*c*aperture S i ≤ aim S j y+aim S j x+θ*‖view S i-view S j‖ := by
  let z := (S.L y).u-(S.L x).u
  have b : |inner ℝ z (view S j)| ≤ aim S j y+aim S j x := by
    unfold z aim
    rw [inner_sub_left]
    exact abs_sub _ _
  have g := (abs_real_inner_le_norm z (view S i-view S j)).trans
    (mul_le_mul_of_nonneg_right p.slope (norm_nonneg _))
  rw [inner_sub_right] at g
  refine p.diff.trans ?_
  change |inner ℝ z (view S i)| ≤ _
  linarith only [b,(abs_sub_abs_le_abs_sub _ _).trans g]

include t
theorem narrow (a : close S c h x u) (b : close S c h y v)
    (cap : ‖view S i-view S j‖ ≤ 1) (f : Fine S c θ h i) (g : Fine S c θ h j)
    (l : aperture S j ≤ aperture S i) :
    c*aperture S i ≤ aim S j y+aim S j x := by
  have z := p.distance t a b cap
  have w : 0 ≤ θ := (norm_nonneg _).trans p.slope
  have e : θ*‖view S i-view S j‖ ≤ c*aperture S i := by
    apply le_of_mul_le_mul_left _ p.ph
    unfold mass at z
    unfold Fine at f g
    linarith only [mul_le_mul_of_nonneg_left z w,mul_le_mul_of_nonneg_right f p.ap.le,
      mul_le_mul_of_nonneg_right g t.ap.le,
      mul_le_mul_of_nonneg_left l (mul_pos p.pc p.ph).le]
  linarith only [p.angles j,e]

omit t in
theorem same (z : Chord S c θ h j x y)
    (cap : ‖view S i-view S j‖ ≤ 1) (f : Fine S c θ h i) (g : Fine S c θ h j) :
    aperture S i ≤ chordRatio c*aperture S j := by
  have a (k : S.label) : close S c h k k := by
    unfold close
    rw [sub_self,norm_zero]
    exact (div_pos (mul_pos p.pc p.ph) (by norm_num : (0:ℝ) < 64)).le
  rcases le_total (aperture S i) (aperture S j) with l|l
  · exact l.trans (le_mul_of_one_le_left z.ap.le (chordRatio_ge p.pc p.cap))
  have b : c*aperture S i ≤ 402*aperture S j := by
    linarith only [p.narrow z (a x) (a y) cap f g l,z.projection z.hit.left,
      z.projection z.hit.right]
  rw [chordRatio,div_mul_eq_mul_div,le_div_iff₀ (pow_pos p.pc 2)]
  linarith only [mul_le_mul_of_nonneg_left b p.pc.le,
    mul_le_mul_of_nonneg_right p.cap z.ap.le,mul_pos (chordCost_pos p.pc) z.ap,z.ap]

theorem forward (a : close S c h x u) (b : close S c h y v)
    (cap : ‖view S i-view S j‖ ≤ 1) (f : Fine S c θ h i) (g : Fine S c θ h j)
    (o : S.d i ≤ S.d j) :
    aperture S i ≤ chordRatio c*aperture S j := by
  rcases le_total (aperture S i) (aperture S j) with l|l
  · exact l.trans (le_mul_of_one_le_left t.ap.le (chordRatio_ge p.pc p.cap))
  have w := pow_le_pow_left₀ (mul_pos p.pc p.ap).le (p.narrow t a b cap f g l) 2
  have m : mass S i+mass S j ≤ 2*(S.d j*aperture S i) := by
    unfold mass
    linarith only [mul_le_mul_of_nonneg_right o p.ap.le,mul_le_mul_of_nonneg_left l t.pd.le]
  have z : ‖S.X j‖*(c*aperture S i)^2 ≤ 8*chordCost c*(S.d j*aperture S i) := by
    have r := mul_le_mul_of_nonneg_left
      (show (c*aperture S i)^2 ≤ 2*((aim S j y)^2+(aim S j x)^2) by
        linarith only [w,sq_nonneg (aim S j y-aim S j x)]) t.length.le
    have u₀ := mul_le_mul_of_nonneg_left m (chordCost_pos p.pc).le
    unfold chordCost at u₀ ⊢
    linarith only [r,u₀,p.station_sq t a b cap p.hit.left p.left,
      p.station_sq t a b cap p.hit.right p.right]
  rw [← t.spread] at z
  rw [chordRatio,div_mul_eq_mul_div,le_div_iff₀ (pow_pos p.pc 2)]
  apply le_of_mul_le_mul_left _ (mul_pos t.length p.ap)
  linarith only [z,mul_pos (mul_pos t.length p.ap) t.ap]

end Chord

end
end Voronoi.Bundle
