import Voronoi.Tilted.Data
import Voronoi.Powers.Reduced

/-!
# Rounding the reciprocal aspect ratio and the reciprocal gap together
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

def Open (n : ℕ) (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  1 ≤ (2*S.d i/Visits.width S i i)^n*Bundle.gap (S.L x).u (S.L y).u

theorem Range.of_gap (p : Data S a t) (k : 1 ≤ n) (v : ∀ ⦃i x y⦄, S.Hit i x y →
    ShortAt S i x y → Open n S i x y) : ∃ b, Range S a (Nat.log 2 n+2) b := by
  let R := fun i => 2*S.d i/Visits.width S i i
  have big (i) (mi : i ∈ S.M) : 2 ≤ R i := ratio_low mi
  have eq (i) (mi : i ∈ S.M) : R i*a i = 2 := by
    have d := S.positive_d _ mi
    have z := p.pa _ mi
    unfold R
    rw [measured p.toMeasurements mi]
    field_simp
  choose! b lo hi using fun i mi => Powers.index (big i mi) n
  refine ⟨b,fun i h => (mul_le_mul_of_nonneg_right (lo i h) (p.pa i h).le).trans_eq
    (eq i h),?_,?_⟩
  · intro i mi
    have w := (le_self_pow₀ (one_le_two.trans (big i mi)) (by omega : n ≠ 0)).trans (hi i mi)
    linarith only [mul_le_mul_of_nonneg_right w (p.pa _ mi).le,eq i mi]
  intro i x y e l
  exact (v e l).trans (mul_le_mul_of_nonneg_right (hi _ e.mem) (Bundle.gap_nonneg ..))

end
end Voronoi.Tilted
