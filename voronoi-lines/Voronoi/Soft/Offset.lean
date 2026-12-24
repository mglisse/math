import Voronoi.Clusters.Count

/-!
# The transverse direction of a short neighbor
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

/-- Project the foot of the shared line onto its short partner. -/
def offset (S : Sample R3 χ) (i : Finset S.label) (x u : S.label) :=
  (S.L u).foot (S.Q i x)-S.Q i x

def size (S : Sample R3 χ) (i : Finset S.label) (x u : S.label) :=
  ‖side S i u x‖

def axis (S : Sample R3 χ) (i : Finset S.label) (x u : S.label) :=
  -ray S i u x

theorem norm_offset (S : Sample R3 χ) (i : Finset S.label) (x u : S.label) :
    ‖offset S i x u‖ = size S i x u := norm_sub_rev _ _

theorem size_le (S : Sample R3 χ) (i : Finset S.label) (x u : S.label) :
    size S i x u ≤ ShortPairs.length S i x u :=
  (side_le _ _ _ _).trans_eq (length_comm _ _ _ _)

theorem size_shift (S : Sample R3 χ) (i j : Finset S.label) (x u : S.label) :
    size S j x u ≤ size S i x u + Chords.slope S x u*‖S.Q i x-S.Q j x‖ := by
  have b := Visits.shift (S.L u) (S.L x) (S.X j) (S.X i)
  rw [dist_comm,dist_eq_norm,add_comm] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right Bundle.gap_le (norm_nonneg _)))

/-- The short chord has transverse fraction at least a constant
times the aspect ratio. Its own direction gap is measured over
the full diameter. -/
structure Chord (S : Sample R3 χ) (a : Finset S.label → ℝ) (K : ℝ)
    (i : Finset S.label) (x u : S.label) : Prop where
  hit : S.Hit i x u
  big : 1 ≤ K
  pa : 0 < a i
  width : a i*ShortPairs.length S i x u ≤ K*size S i x u
  slow : Chords.slope S x u*S.d i ≤ K*size S i x u
  cap : Chords.slope S x u ≤ 1/2

namespace Chord
variable (b : Chord S a K i x u)
include b

theorem pk : 0 < K := one_pos.trans_le b.big
theorem pos : 0 < ShortPairs.length S i x u := length_pos b.hit
theorem pr : 0 < S.r i := S.positive_r _ b.hit.mem
theorem pd : 0 < S.d i := S.positive_d _ b.hit.mem
theorem wide : 0 < size S i x u :=
  pos_of_mul_pos_right ((mul_pos b.pa b.pos).trans_le b.width) b.pk.le

theorem unit : ‖axis S i x u‖ = 1 := by rw [axis,norm_neg,ray_unit _ _ _ _ b.wide]

theorem dot (N : R3) :
    size S i x u * inner ℝ (axis S i x u) N = inner ℝ N (offset S i x u) := by
  rw [real_inner_comm N (axis S i x u),← real_inner_smul_right,axis,smul_neg,size,ray,← Frame.dir_eq b.wide]
  simp [side,Site.residual,offset]

theorem perp : 2*|inner ℝ (S.L x).u (axis S i x u)| ≤ 1 := by
  have h := abs_real_inner_le_norm ((S.L u).u-(S.L x).u) (axis S i x u)
  rw [b.unit,mul_one,inner_sub_left,axis,inner_neg_right,ray_orth,neg_zero,zero_sub,abs_neg] at h
  have w := h.trans b.cap
  unfold axis
  linarith only [w]

end Chord

end
end Voronoi.Soft
