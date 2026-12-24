import Voronoi.Chords.Large

/-!
# Two one-sided bounds using almost equal normals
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

/-- Control both components along the first normal. Adding and
subtracting the drift along the second normal costs the box width
times the change of view. -/
theorem screen (nx : ‖X‖ = 1) (ny : ‖Y‖ = 1) (cap : ‖X-Y‖ ≤ 1) (nu : ‖U‖ = 1)
    (n : ‖N‖ = 1) (tr : 2*|inner ℝ U N| ≤ 1) (near : ‖N-T‖ ≤ 1/100)
    (l : inner ℝ N Y ≤ A) (r : inner ℝ T X ≤ B) :
    ‖X-Y‖ ≤ 20*(|inner ℝ U X|+|inner ℝ U Y| + 2*|inner ℝ N X| + |inner ℝ T Y| +
      |A|+|B|) := by
  have v := across (by norm_num : (0:ℝ) < 1/2) nu n (by linarith only [tr]) X Y nx ny cap
  have w := (real_inner_le_norm (N-T) (X-Y)).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at w
  have s : |inner ℝ N Y| ≤ |inner ℝ N X|+|inner ℝ T Y|+|A|+|B|+‖X-Y‖/100 := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [r,w,neg_le_abs (inner ℝ N X),neg_le_abs (inner ℝ T Y),le_abs_self B,
        abs_nonneg A]
    linarith only [l,le_abs_self A,abs_nonneg B,abs_nonneg (inner ℝ N X),abs_nonneg (inner ℝ T Y),
      norm_nonneg (X-Y)]
  linarith only [s,v,norm_nonneg (X-Y)]

theorem screen_pos (nx : ‖X‖ = 1) (ny : ‖Y‖ = 1) (cap : ‖X-Y‖ ≤ 1) (nu : ‖U‖ = 1)
    (n : ‖N‖ = 1) (tr : 2*|inner ℝ U N| ≤ 1) (near : ‖N-T‖ ≤ 1/100)
    (l : inner ℝ N Y ≤ A) (r : inner ℝ T X ≤ B) (a : 0 ≤ A) (b : 0 ≤ B) :
    ‖X-Y‖ ≤ 20*(|inner ℝ U X|+|inner ℝ U Y| + 2*|inner ℝ N X| + |inner ℝ T Y| +
      A+B) := by
  simpa only [abs_of_nonneg a,abs_of_nonneg b] using screen nx ny cap nu n tr near l r

def High (S : Sample R3 χ) (c : ℝ) (x y : S.label) (i : Finset S.label) :=
  10000000000*slope S x y * S.d i ≤ c^2*width S x y

def speed (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  mass S i / width S x y

namespace Mixed
variable (p : Mixed S c i x y)
include p

theorem fast : 0 < speed S i x y := div_pos p.ma p.pw

theorem rate : width S x y * speed S i x y = mass S i :=
  mul_div_cancel₀ _ p.pw.ne'

theorem size_speed : aperture S i ≤ speed S i x y := by
  apply le_of_mul_le_mul_left _ p.pw
  rw [p.rate,mass]
  exact mul_le_mul_of_nonneg_right p.narrow p.ap.le

theorem dot_lower : 4*c^2*speed S i x y ≤ inner ℝ (axis S x y) (view S i) := by
  apply le_of_mul_le_mul_left _ p.pw
  rw [p.axis_dot,mul_left_comm,p.rate]
  unfold spanVec
  linarith only [p.offset_pos]

theorem dot_upper : |inner ℝ (axis S x y) (view S i)| ≤ 25000*speed S i x y := by
  rw [abs_of_nonneg ((mul_nonneg (by positivity) p.fast.le).trans p.dot_lower)]
  apply le_of_mul_le_mul_left _ p.pw
  rw [p.axis_dot,mul_left_comm,p.rate]
  unfold spanVec
  linarith only [p.offset_le]

theorem normal (hi : High S c x y i) {z : S.label} (e : z ∈ ({x,y} : Finset S.label)) :
    2*|inner ℝ (S.L z).u (axis S x y)| ≤ 1 := by
  have a : |inner ℝ (S.L z).u (spanVec S x y)| ≤ slope S x y*S.d i := by
    have l : c/10*S.d i ≤ S.d i := by
      linarith only [p.pd,mul_le_mul_of_nonneg_right p.cap p.pd.le]
    unfold spanVec slope
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · have h := abs_real_inner_le_norm ((S.L y).u-(S.L z).u) (S.L y).p
      rw [inner_sub_left,Site.direction_orth] at h
      rw [inner_sub_right,Site.direction_orth]
      exact h.trans (mul_le_mul_of_nonneg_left (p.off.trans l) (norm_nonneg _))
    have h := abs_real_inner_le_norm ((S.L z).u-(S.L x).u) (S.L x).p
    rw [inner_sub_left,Site.direction_orth] at h
    rw [inner_sub_right,Site.direction_orth]
    exact h.trans (mul_le_mul_of_nonneg_left (p.left.trans l) (norm_nonneg _))
  rw [real_inner_comm,← p.axis_dot,abs_mul,abs_of_pos p.pw,real_inner_comm] at a
  apply le_of_mul_le_mul_left _ p.pw
  unfold High at hi
  linarith only [a,hi,mul_le_mul_of_nonneg_right p.unit_sq p.pw.le,p.pw]

end Mixed

end
end Voronoi.Chords
