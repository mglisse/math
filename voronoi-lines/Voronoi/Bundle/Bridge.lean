import Voronoi.Bundle.Scale
import Voronoi.Bundle.WindowTest

/-!
# The two tests in the translated frame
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

namespace Scale
variable (p : Scale c δ θ N S w)
include p

theorem window
    (fit : ∀ i ∈ S.M, ∀ x ∈ i,
      dist (stretch N θ (S.Q i x)) (stretch N θ 0) ≤ 201*w i) :
    Window c δ θ N S w := by
  refine ⟨p.pt,p.cap,p.small,fun _ m _ h => p.close m h,fun _ _ _ l => p.turn l,
    fun _ _ _ l => p.angle l,p.length,p.width,?_,?_⟩
  · intro j hj x hx
    simpa only [dist_zero_right] using (expanded (N:=N) p.pt (S.Q j x) 0).trans (fit j hj x hx)
  · intro j hj x hx
    have e := near_offset p.pt p.unit (S.L x) (p.close hj hx) (S.X j) (fit _ hj _ hx)
    linarith only [e,mul_pos p.pt (p.gauge.positive _ hj)]

theorem room (a : 0 < c) (r₀ : S.Hit i x y) : Room S w c θ i x y := by
  unfold Room
  linarith only [p.chord r₀,norm_sub_le (S.L x).p (S.L y).p,
    mul_pos (mul_pos a p.pt) (p.gauge.positive _ r₀.mem)]

theorem width_bound (m₀ : i ∈ S.M) :
    100*c*θ*w i ≤ S.d i := by
  obtain ⟨x,hx,y,hy,d⟩ := (S.s.mark _ m₀).attained
  change dist (S.Q i x) (S.Q i y) = S.d i at d
  have ne : x ≠ y := by
    rintro rfl
    rw [dist_self] at d
    exact (S.positive_d i m₀).ne d
  have t := mul_le_mul_of_nonneg_left (p.lower ⟨m₀,hx,hy,ne⟩) p.pt.le
  have v := contract p.pt p.cap p.unit (S.Q i x) (S.Q i y)
  linarith only [t,d,v]

/-- At the origin chosen in the ordinary diameter test, the scaled
norms of all the contacts remain bounded by eight group widths. -/
theorem band (a : 0 < c) (s₀ : 0 < B) (size : ∀ i ∈ S.M, w i ∈ Set.Icc B (2*B))
    (fit : ∀ i ∈ S.M, ∀ x ∈ i,
      dist (stretch N θ (S.Q i x)) (stretch N θ 0) ≤ 8*B)
    (pos : Positioned S) : Band c θ (16*θ*B) S := by
  refine ⟨mul_pos (mul_pos (by norm_num) p.pt) s₀,p.pt,p.step,p.length,?_,?_,?_,
    fun _ _ _ z => p.turn z.symm,?_⟩
  · intro i hi
    linarith only [mul_le_mul_of_nonneg_left ((p.width _ hi).trans (size _ hi).2) p.pt.le,
      mul_pos p.pt s₀]
  · intro i hi
    linarith only [p.width_bound hi,mul_le_mul_of_nonneg_left (size _ hi).1
      (mul_pos a p.pt).le,mul_pos (mul_pos a p.pt) s₀]
  · intro i hi x hx
    have e := near_offset p.pt p.unit (S.L x) (p.close hi hx) (S.X i) (fit _ hi _ hx)
    linarith only [e]
  intro i x y v₀
  have b := p.chord v₀
  linarith only [b,mul_le_mul_of_nonneg_left (pos _ v₀.mem _ v₀.left) p.pt.le,
    mul_le_mul_of_nonneg_left (pos _ v₀.mem _ v₀.right) p.pt.le,
    mul_le_mul_of_nonneg_left (size _ v₀.mem).1 (mul_pos a p.pt).le,mul_pos (mul_pos a p.pt) s₀]

end Scale

end
end Voronoi.Bundle
