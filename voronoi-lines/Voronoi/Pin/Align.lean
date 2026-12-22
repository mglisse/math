import Voronoi.Pin.Normals
import Voronoi.Bundle.Align

/-!
# A common scale for the angles and an upper bound on transverse displacement
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Slender {α : Type} (L : α → Site R3) (τ : ℝ) (I : Finset α)
    (X : R3) (s d : ℝ) : Prop where
  pos : 0 < s
  angle : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → gap (L x).u (L y).u ∈ Set.Icc (τ*s) s
  across : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → τ*‖(L x).residual ((L y).foot X)‖ ≤ s*d

def InPatch (τ κ : ℝ) (S : Sample R3) :=
  ∃ a : ℝ, 0 < a ∧ a ≤ κ ∧ ∃ N : R3, ‖N‖ = 1 ∧
  ∀ i ∈ S.M, (∀ x ∈ i, gap (S.L x).u N ≤ 4*a) ∧
    ∃ s, s ∈ Set.Icc a (2*a) ∧ Slender S.L τ i (S.X i) s (S.d i)

theorem measured_upper (p : 0 < τ) (pa : 0 < a) (lo : 8 ≤ K) (hi : 4 ≤ τ*K)
    (n : ‖N‖ = 1) (m : i ∈ S.M)
    (v : ∀ x ∈ i, gap (S.L x).u N ≤ 4*a) (cap : s ≤ 2*a)
    (w : Slender S.L τ i (S.X i) s (S.d i)) (hx : x ∈ i) (hy : y ∈ i) :
    dist (stretch N (K*a) (S.Q i x)) (stretch N (K*a) (S.Q i y)) ≤ S.d i := by
  have d := S.positive_d _ m
  rcases eq_or_ne x y with rfl|e
  · rw [dist_self]; exact d.le
  let A := (S.L x).face N
  have eq : ‖Height.h A.u (S.Q i y-S.Q i x)‖ = ‖(S.L x).residual (S.Q i y)‖ := by
    have r := ((S.L x).face_same N).foot
    change ‖Height.h ((S.L x).face N).u (S.Q i y-(S.L x).foot (S.X i))‖ = _
    conv_lhs => rw [← r (S.X i),Bundle.residual]
    rw [Site.residual,r,Site.residual]
  have pk : 0 < K := by linarith only [lo]
  have t := mul_pos pk pa
  have z : dist (S.Q i y) (S.Q i x) ≤ S.d i := (S.s.mark _ m).spread _ hy _ hx
  rw [dist_comm,measured t,max_le_iff,inv_mul_le_iff₀ t]
  refine ⟨z,?_⟩
  have l := Bundle.projection n A.unit (S.Q i y-S.Q i x)
  rw [eq,norm_sub_rev,face_gap (S.L x) n,← dist_eq_norm] at l
  have h : ‖(S.L x).residual (S.Q i y)‖ ≤ K*a/2*S.d i := by
    apply le_of_mul_le_mul_left _ p
    have b : τ*‖(S.L x).residual (S.Q i y)‖ ≤ s*S.d i := w.across _ hx _ hy e
    linarith only [b,mul_le_mul_of_nonneg_right cap d.le,
      mul_le_mul_of_nonneg_right hi (mul_pos pa d).le]
  linarith only [l,h,mul_le_mul (v _ hx) z dist_nonneg (by positivity),
    mul_le_mul_of_nonneg_right lo (mul_pos pa d).le]

theorem patch_cone (p : 0 < τ) (lo : 8 ≤ K) (hi : 4 ≤ τ*K)
    (size : K*κ ≤ 1) (small : 402*(K*κ) ≤ δ) (b : InPatch τ κ S)
    (narrow : ∀ i ∈ S.M, 201*S.d i < S.r i) :
    ∃ N, Tight (τ/K) δ (orient S N) := by
  obtain ⟨a,pa,cap,N,n,h⟩ := b
  choose! s band rel using fun i m => (h i m).2
  have pk : 0 < K := by linarith only [lo]
  have u := mul_le_mul_of_nonneg_left cap pk.le
  refine ⟨N,K*a,N,⟨mul_pos pk pa,n,u.trans size,?_,?_,narrow,?_⟩,by linarith only [small,u]⟩
  · intro i m x l
    exact (face_gap (S.L x) n).le.trans (by
      linarith only [(h i m).1 x l,mul_le_mul_of_nonneg_right lo pa.le])
  · intro i x y e
    have m : i ∈ S.M := e.mem
    rw [← mul_assoc,div_mul_cancel₀ _ pk.ne']
    exact (mul_le_mul_of_nonneg_left (band i m).1 p.le).trans
      (((rel i m).angle _ e.left _ e.right e.ne).1.trans (orient_gap S N x y))
  intro i m x l y r
  rw [orient_Q,orient_Q]
  exact measured_upper p pa lo hi n m (h i m).1 (band i m).2 (rel i m) l r

end
end Voronoi.Pin
