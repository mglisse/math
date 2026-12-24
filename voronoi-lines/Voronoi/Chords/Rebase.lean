import Voronoi.Chords.Descent

/-!
# A lower bound for each offset after recentering
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

theorem err_dist (S : Sample R3 χ) (O : R3) (x y : S.label) :
    |width (S.inUnits O one_pos) x y-width S x y| ≤
      |inner ℝ (S.L x).u O|+|inner ℝ (S.L y).u O| := by
  let T := S.inUnits O one_pos
  have e : spanVec T x y - spanVec S x y =
      ((T.L x).p-((S.L x).p-O))-((T.L y).p-((S.L y).p-O)) := by
    unfold spanVec
    abel
  refine (abs_norm_sub_norm_le (spanVec T x y) (spanVec S x y)).trans ?_
  rw [e]
  exact (norm_sub_le _ _).trans_eq (congrArg₂ (· + ·) (moved_error S O x) (moved_error S O y))

structure Stable (S : Sample R3 χ) (F : S.label → S.label → Prop) (c H : ℝ) (O : R3) : Prop
    extends Cluster S F c H O where
  lower : ∀ ⦃x y⦄, F x y → H ≤ 2*width S x y
  small : ∀ ⦃x y⦄, F x y → slope S x y*‖O‖ ≤ c/10000*H

namespace Stable
variable (p : Stable S F c H O)
include p

theorem err (e : F x y) :
    |inner ℝ (S.L x).u O| ≤ c/5000*H ∧ |inner ℝ (S.L y).u O| ≤ c/5000*H :=
  ⟨(along_error _ _ _).trans (by linarith only [p.site e,mul_pos p.pc p.ph]),
   (other_error _ _ x _).trans (by linarith only [p.site e,p.small e])⟩

theorem apart (l : c ≤ 1/4) (e : F x y) :
    c/2*(2*H) ≤ width (S.inUnits O one_pos) x y := by
  obtain ⟨a,b⟩ := p.err e
  linarith only [(abs_le.mp (err_dist S O x y)).1,a,b,p.lower e,
    mul_le_mul_of_nonneg_right l p.ph.le,p.ph]

theorem meet (e : F x y) (f : F u v) :
    Bundle.close (S.inUnits O one_pos) (c/2) (2*H) x u ∧
    Bundle.close (S.inUnits O one_pos) (c/2) (2*H) y v := by
  obtain ⟨a,b⟩ := p.err e
  obtain ⟨d,r⟩ := p.err f
  obtain ⟨s,t⟩ := p.close f e
  constructor
  · have z := (le_abs_self _).trans (err_dist S O u x)
    change c/2*(2*H)/64 ≥ width (S.inUnits O one_pos) u x
    change width S u x ≤ _ at s
    linarith only [z,a,d,s,mul_pos p.pc p.ph]
  have z := (le_abs_self _).trans (err_dist S O v y)
  change c/2*(2*H)/64 ≥ width (S.inUnits O one_pos) v y
  change width S v y ≤ _ at t
  linarith only [z,b,r,t,mul_pos p.pc p.ph]

end Stable

variable {W₀ : Table S n}

theorem stable (p : Reserved S F W₀ c δ B A K R) (hi : Above S F W₀ c)
    (t : Fin n) (e : F x y) (b : Band (S:=S) F (width S) H)
    (box : Cluster S F c H (S.L x).p) : Stable S F c H (S.L x).p := by
  refine ⟨box,fun _ _ h => (b h).2,?_⟩
  intro u v f
  have m := p.mixed f t
  have w := hi f f t
  unfold High at w
  linarith only [w,mul_le_mul_of_nonneg_left (p.off e f t).1 m.ps.le,
    mul_le_mul_of_nonneg_left (b f).1 (sq_nonneg c),mul_pos m.pc box.ph,
    mul_le_mul_of_nonneg_right (show c^2 ≤ c by
      simpa [sq] using mul_le_of_le_one_left m.pc.le m.cap) box.ph.le]

end
end Voronoi.Chords
