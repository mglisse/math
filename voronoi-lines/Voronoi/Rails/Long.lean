import Voronoi.Rails.End

/-!
# The aspect range at a shared long-pair record
-/

namespace Voronoi.Rails

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ℝ} {Y₀ Y₁ : R3}
open Powers

open Stretch

structure Both (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y z : S.label) (A : ℝ) : Prop
    extends Thin S a t i x y A where
  long : Visit S a t i x z

namespace Both
variable (p : Both S a t i x y z A)
include p

theorem ratio :
    ∃ κ, κ ≤ 1 ∧ 1 ≤ A*κ ∧ Partner S a i x z y κ := by
  let κ := length S i x y / length S i x z
  have b := length_pos p.long.hit
  have l : κ*length S i x z = length S i x y := div_mul_cancel₀ _ b.ne'
  have k : 1 ≤ A*κ := by
    apply le_of_mul_le_mul_right _ b
    rw [mul_assoc,l,one_mul]
    exact p.long.bound.trans p.real
  refine ⟨κ,?_,k,p.hit,l,?_,?_⟩
  · apply le_of_mul_le_mul_right _ b
    rw [l,one_mul]
    have v := p.short
    unfold ShortAt at v
    linarith only [v,p.long.long]
  · rw [Chords.slope,norm_sub_rev]; exact p.aligned
  have w : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  have v := mul_le_mul (one_le_pow₀ (n:=2) k) p.broad zero_le_one (sq_nonneg _)
  rw [one_mul] at v
  apply le_of_mul_le_mul_left _ (pow_pos p.pos 3)
  calc
    _ = (10^13*A^3)*width S i x y := by ring
    _ ≤ A^100*width S i x y := by
      apply mul_le_mul_of_nonneg_right _ w
      exact (mul_le_mul_of_nonneg_right (show 10^13 ≤ A from le_trans (by norm_num) p.big)
        (pow_nonneg p.pos.le _)).trans (by rw [← pow_succ']; exact pow_le_pow_right₀ p.one (by decide))
    _ ≤ S.d i := p.thin
    _ ≤ (A*κ)^2*(A*a i)*S.d i := le_mul_of_one_le_left p.pd.le v
    _ = _ := by ring

theorem drop (g : 1 ≤ A*κ) (h : 0 < a j) (d : A^4*a j ≤ 1) :
    10^46*a j ≤ κ*a i^2 := by
  have e := mul_le_mul g (one_le_pow₀ (n:=2) p.broad) zero_le_one (zero_le_one.trans g)
  rw [one_mul] at e
  apply le_of_mul_le_mul_left _ (pow_pos p.pos 3)
  calc
    _ = (10^46*A^3)*a j := by ring
    _ ≤ A^4*a j := mul_le_mul_of_nonneg_right (by
      rw [pow_succ' A 3]
      exact mul_le_mul_of_nonneg_right (show 10^46 ≤ A from le_trans (by norm_num) p.big) (pow_nonneg p.pos.le _)) h.le
    _ ≤ A*κ*(A*a i)^2 := d.trans e
    _ = _ := by ring

theorem close (q : Tilted.Located S t O ρ i) (l : Tilted.Located S t O ρ j)
    (e : Tilted.End S j x) : ‖S.Q i x-S.Q j x‖ ≤ 10^28*t i := by
  rw [← dist_eq_norm]
  linarith only [q.close ⟨_,p.hit,p.short⟩,l.close e,q.large,p.pt,
    dist_triangle_left (S.Q i x) (S.Q j x) O]

theorem fall (q : Both S a t j x v z B)
    (h : Tilted.Located S t O ρ i) (l : Tilted.Located S t O ρ j)
    (d : A^4*a j ≤ 1) : ∃ κ, Fall S a t i j x z κ ∧ Partner S a i x z y κ := by
  obtain ⟨κ,u,g,r⟩ := p.ratio
  exact ⟨κ,⟨p.long,q.long,p.close h l ⟨_,q.hit,q.short⟩,u,p.drop g q.pa d⟩,r⟩

end Both

end
end Voronoi.Rails
