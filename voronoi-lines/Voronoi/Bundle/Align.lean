import Voronoi.Bundle.Relative
import Voronoi.Bundle.Cone
import Voronoi.Bundle.Sum

/-!
# From relative separation to the stretched spatial order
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

theorem achieved (h : i ∈ S.M) : ∃ x y, S.Hit i x y ∧ dist (S.Q i x) (S.Q i y) = S.d i := by
  obtain ⟨x,hx,y,hy,e⟩ := (S.s.mark i h).attained
  refine ⟨x,y,⟨h,hx,hy,?_⟩,e⟩
  rintro rfl
  rw [dist_self] at e
  exact (S.positive_d i h).ne e

theorem lengths {W : ℝ} (p : Relative S.L τ i (S.X i) s d W) (m : i ∈ S.M) :
    S.d i ≤ d ∧ S.d i ≤ W := by
  obtain ⟨x,y,e,t⟩ := achieved m
  rw [← t]
  exact ⟨(p.real _ e.left _ e.right e.ne).2,(le_max_left _ _).trans
    (p.wide _ e.left _ e.right e.ne).2⟩

theorem orient_gap (S : Sample R3 χ) (N : R3) (x y : S.label) :
    gap (S.L x).u (S.L y).u ≤ ‖((orient S N).L x).u-((orient S N).L y).u‖ := by
  apply le_trans _ gap_le
  apply le_of_eq
  apply gap_change (S.L x).unit (S.L y).unit ((orient S N).L x).unit ((orient S N).L y).unit
  change _ = |inner ℝ ((S.L x).face N).u ((S.L y).face N).u|
  rw [((S.L x).face_same N).angle,real_inner_comm (((S.L y).face N).u) ((S.L x).u),
    ((S.L y).face_same N).angle,real_inner_comm]

def InCone (τ κ : ℝ) (S : Sample R3 χ) :=
  ∃ a : ℝ, 0 < a ∧ a ≤ κ ∧ ∃ N : R3, ‖N‖ = 1 ∧
  ∀ i ∈ S.M, (∀ x ∈ i, gap (S.L x).u N ≤ 4*a) ∧
    ∃ s d W, s ∈ Set.Icc a (2*a) ∧ Relative S.L τ i (S.X i) s d W

theorem scale_of_cone {κ : ℝ} (pc : 0 < c) (sc : c ≤ 1) (t : 10000*c ≤ τ)
    (u : 16*κ ≤ c) (v : 402*(8*κ) ≤ δ*c) (b : InCone τ κ S)
    (narrow : ∀ i ∈ S.M, 201*S.d i < S.r i) :
    ∃ N, Aligned c δ (orient S N) := by
  obtain ⟨a,pa,cap,N,n,h⟩ := b
  choose! s d W band rel using fun i m => (h i m).2
  have near (i) (m : i ∈ S.M) (x) (l : x ∈ i) : gap (S.L x).u N ≤ 8*a/2 := by
    linarith only [(h i m).1 x l]
  have upper (i) (m : i ∈ S.M) : S.d i ≤ W i := (lengths (rel i m) m).2
  have z (i) (m : i ∈ S.M) (x) (l : x ∈ i) (y) :=
    comparison (S.L x) (S.L y) (S.X i) (rel i m).pos (by linarith only [(band i m).2,pa] : s i ≤ 8*a)
      (by linarith only [(band i m).1]) n (near i m x l)
  have pos : 0 < τ := lt_of_lt_of_le (by positivity) t
  refine ⟨N,8*a,N,fun i => 2 * W i,by positivity,n,by linarith only [cap,u,sc],
    by linarith only [cap,u],by linarith only [cap,v],?_,?_,narrow,?_,?_,?_,?_⟩
  · intro i m x l
    exact (face_gap (S.L x) n).le.trans (near i m x l)
  · intro i x y e
    have m : i ∈ S.M := e.mem
    refine le_trans ?_ (orient_gap S N x y)
    refine le_trans ?_ ((rel i m).angle _ e.left _ e.right e.ne).1
    linarith only [mul_le_mul_of_nonneg_right t pa.le,
      mul_le_mul_of_nonneg_left (band i m).1 pos.le,mul_pos pc pa]
  · intro i m
    change S.d i ≤ 2*W i
    linarith only [upper i m,S.positive_d i m]
  · intro i x y e
    have m : i ∈ S.M := e.mem
    rw [orient_Q,orient_Q]
    refine le_trans ?_ ((rel i m).real _ e.left _ e.right e.ne).1
    exact mul_le_mul (by linarith only [t,pc] : 6*c ≤ τ) (lengths (rel i m) m).1
      (S.positive_d i m).le pos.le
  · intro i x y e
    have m : i ∈ S.M := e.mem
    rw [orient_Q,orient_Q]
    have w := (S.positive_d i m).trans_le (upper _ m)
    change 100 * c * (2 * W i) ≤ dist (stretch N (8*a) ((S.L x).foot (S.X i)))
      (stretch N (8*a) ((S.L y).foot (S.X i)))
    linarith only [((rel i m).wide _ e.left _ e.right e.ne).1,(z i m x e.left y).2,
      mul_le_mul_of_nonneg_right t w.le,mul_pos pc w]
  · intro i m x l y r
    rw [orient_Q,orient_Q]
    by_cases ne : x = y
    · subst y
      rw [dist_self]
      exact mul_nonneg (by norm_num) ((S.positive_d i m).le.trans (upper _ m))
    exact (z i m x l y).1.trans (mul_le_mul_of_nonneg_left ((rel i m).wide _ l _ r ne).2
      (by norm_num))

end
end Voronoi.Bundle
