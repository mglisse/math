import Voronoi.Bundle.Changing
import Voronoi.Bundle.BandTest

/-!
# The first observation makes every tested offset small
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Window (c δ θ : ℝ) (N : R3) (S : Sample R3 χ) (w : Finset S.label → ℝ) : Prop where
  pt : 0 < θ
  cap : θ ≤ 1
  small : 402*θ ≤ δ*c
  facing : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ θ
  turn : ∀ ⦃i x y⦄, S.Hit i x y → ‖(S.L x).u-(S.L y).u‖ ≤ θ
  angle : ∀ ⦃i x y⦄, S.Hit i x y → c*θ ≤ ‖(S.L x).u-(S.L y).u‖
  length : ∀ i ∈ S.M, 201*S.d i < S.r i
  width : ∀ i ∈ S.M, S.d i ≤ w i
  reach : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i
  bound : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).p‖ ≤ 500*θ*w i

/-- Only the tested pair needs the lower bound. Other contacts at the
same mark are allowed to be arbitrarily close. -/
def Room (S : Sample R3 χ) (w : Finset S.label → ℝ) (c θ : ℝ)
    (i : Finset S.label) (x y : S.label) :=
  10*c*θ*w i ≤ ‖(S.L x).p‖+‖(S.L y).p‖+θ*(‖S.Q i x‖+‖S.Q i y‖)

def broad (A : Series S w n K) (c θ : ℝ) (x y : S.label) :=
  ∀ t, ∃ i ∈ A.part t, S.Hit i x y ∧ Room S w c θ i x y

structure Spacing (c R K : ℝ) : Prop where
  pc : 0 < c
  cap : c ≤ 1
  high : 100*201 ≤ c^2/10*K
  jump : R ≤ c*K
  tight : 50000*cone (16/c) ≤ c^3*K

theorem spacing_exists (p : 0 < c) (a : c ≤ 1) (R : ℝ) : ∃ K, Spacing c R K := by
  let k := (100:ℝ)*201/(c^2/10)
  let t := 50000*cone (16/c)/c^3
  refine ⟨max k (max (R/c) t),p,a,?_,?_,?_⟩
  · rw [mul_comm (c^2/10),← div_le_iff₀ (by positivity)]
    exact le_max_left _ _
  · rw [mul_comm c,← div_le_iff₀ p]
    exact le_max_of_le_right (le_max_left _ _)
  rw [mul_comm (c^3),← div_le_iff₀ (by positivity)]
  exact le_max_of_le_right (le_max_right _ _)

namespace Window
variable (p : Window c δ θ N S w) (g : Spacing c R K) {A₀ : Series S w (n+2) K}
include p

theorem pos (m₀ : i ∈ S.M) : 0 < w i := (S.positive_d _ m₀).trans_le (p.width _ m₀)

theorem offsets (A₀ : Series S w (n+2) K) :
    ∃ B, 0 < B ∧ (∀ ⦃x y⦄, A₀.record x y → ‖(S.L x).p‖ ≤ 500*θ*B) ∧
      ∀ t i, i ∈ A₀.part (innerStep t) → K*B ≤ w i := by
  obtain ⟨j,h,z⟩ := exists_max_image (A₀.part 0) w (A₀.full 0)
  refine ⟨w j,p.pos (A₀.sub 0 h),?_,fun t i m₀ => (A₀.gaps (before t) _ h i m₀).le⟩
  intro x y g
  obtain ⟨i,m₀,l⟩ := g 0
  exact (p.bound _ l.mem _ l.left).trans (mul_le_mul_of_nonneg_left (z _ m₀)
    (mul_pos (by norm_num) p.pt).le)

include g

theorem small_offset (pb : 0 < B) (o : K*B ≤ w i) :
    500*θ*B ≤ c^2/10*(θ*w i) := by
  linarith only [mul_le_mul_of_nonneg_right g.high (mul_pos p.pt pb).le,
    mul_le_mul_of_nonneg_left o (mul_pos (pow_pos g.pc 2) p.pt).le,mul_pos p.pt pb]

theorem far (pb : 0 < B) (o : K*B ≤ w i) (m₀ : S.Hit i x y)
    (bx : ‖(S.L x).p‖ ≤ 500*θ*B) (by₀ : ‖(S.L y).p‖ ≤ 500*θ*B) :
    Room S w c θ i x y → 6*c*w i ≤ ‖S.Q i x‖+‖S.Q i y‖ := by
  intro room
  unfold Room at room
  have t := p.small_offset g pb o
  have l := mul_pos (mul_pos g.pc p.pt) (p.pos m₀.mem)
  apply le_of_mul_le_mul_left _ p.pt
  linarith only [t,l,bx,by₀,room,mul_le_mul_of_nonneg_right g.cap l.le]

theorem mixed (pb : 0 < B) (o : K*B ≤ w i) (m₀ : S.Hit i x y)
    (bx : ‖(S.L x).p‖ ≤ 500*θ*B) (by₀ : ‖(S.L y).p‖ ≤ 500*θ*B)
    (wide : c*w i ≤ S.d i) (tiny : ‖S.Q i x‖ ≤ c/10*S.d i)
    (large : 4*c*S.d i ≤ ‖S.Q i y‖) :
    Thin S c θ (500*θ*B) i x y ∧ Restricted S c θ (500*θ*B) i := by
  have t := p.small_offset g pb o
  have u := mul_le_mul_of_nonneg_left wide (mul_pos g.pc p.pt).le
  have v := mul_pos p.pt (S.positive_d _ m₀.mem)
  have short : 500*θ*B ≤ c/10*S.d i := by
    linarith only [t,u,mul_le_mul_of_nonneg_right p.cap (mul_pos g.pc
      (S.positive_d _ m₀.mem)).le]
  have z : Visit S c i x y :=
    ⟨pose g.cap m₀ (p.length _ m₀.mem) tiny,m₀,g.pc,g.cap,tiny,large,by₀.trans short⟩
  refine ⟨⟨z,p.pt,p.cap,bx,by₀,p.angle m₀,p.turn m₀,short,?_⟩,?_⟩
  · linarith only [t,u,v,mul_le_mul_of_nonneg_right g.cap v.le]
  unfold Restricted
  linarith only [mul_le_mul_of_nonneg_right g.tight (mul_pos p.pt pb).le,
    mul_le_mul_of_nonneg_left o (mul_pos (pow_pos g.pc 3) p.pt).le,
    mul_le_mul_of_nonneg_left wide (mul_pos (pow_pos g.pc 2) p.pt).le]

end Window

end
end Voronoi.Bundle
