import Voronoi.Exponent.TallResidual
import Voronoi.Exponent.Normalize

/-!
# Diameter normalization and local high witnesses on a band
-/

namespace Voronoi.Exponent.Tall

open Height Finset Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N : E} {C K H : ℝ} {i j : Finset S.label} {x : S.label}
variable {q : ℕ}

structure Band (S : Sample E χ) (N : E) (K : ℝ) : Prop where
  unit : ‖N‖ = 1
  big : 1 ≤ K
  diam : ∀ i ∈ S.M, S.d i ∈ Set.Icc (1:ℝ) 2
  tall : ∀ i ∈ S.M, 2*K ≤ S.Z N i
  high : ∀ i ∈ S.M, ∀ x ∈ i, High N (S.L x) (S.X i) (S.Z N i) K

def AllHeights (K : ℝ) (S : Sample E χ) := ∃ N, Band S N K
def Terminal (K : ℝ) (S : Sample E χ) :=
  ∃ N, Band S N K ∧ OneBand S.M (S.Z N)

namespace Band

variable (b : Band S N K)
include b

theorem sub {U : Finset (Finset S.label)} (a : U ⊆ S.M) : Band (S.within U a) N K :=
  ⟨b.unit,b.big,fun _ h => b.diam _ (a h),fun _ h => b.tall _ (a h),
    fun _ h => b.high _ (a h)⟩

theorem pos (hi : i ∈ S.M) : 0 < S.Z N i := by linarith only [b.big,b.tall _ hi]

theorem center (hi : i ∈ S.M) : ‖S.W N i‖ ≤ K := by
  obtain ⟨x,hx,_⟩ := Sample.far hi
  exact (b.high _ hi _ hx).hor

theorem lower_high (hi : i ∈ S.M) (hx : x ∈ i) (ph : 0 < H) (low : H ≤ S.Z N i) :
    High N (S.L x) (S.X i) H K := by
  have g := b.high _ hi _ hx
  exact ⟨low,g.hor,g.bound,g.tilt.trans
    (div_le_div_of_nonneg_left (zero_le_one.trans b.big) ph low)⟩

theorem depth (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (hy : x ∈ j)
    (gap : 200*K^2*S.Z N i ≤ S.Z N j) :
    1/8 ≤ ‖rad N (S.X i) (S.L x)‖ := by
  obtain ⟨y,h,far⟩ := (S.s.mark i hi).far (S.Q i x)
  rw [dist_eq_norm] at far
  exact residual_bound b.unit (zero_lt_one.trans_le b.big) (b.high _ hi _ hx).bound
    (b.tall _ hi) ((S.s.mark _ hi).wins.tie hx h)
    ((div_le_div_of_nonneg_right (b.diam _ hi).1 (by norm_num : (0:ℝ) ≤ 2)).trans far)
    (b.high _ hi _ h).bound (b.high _ hj _ hy).bound (b.center hj)
    ((S.s.mark _ hj).wins.win hy y) gap

end Band

theorem normalize_at (big : 201 ≤ C) (ht : 8*C ≤ H)
    (sm : SmallDiameter H S) (a : Axis S N C) {D : ℝ} (p : 0 < D)
    (w : ∀ i ∈ S.M, S.d i ∈ Set.Icc D (2*D)) : Band (S.scaled p) N (2*C) := by
  refine ⟨a.unit,by linarith only [big],
    fun i hi => normal_band p (w _ hi),?_,?_⟩
  have cap (i) (hi : i ∈ S.M) : 2*(2*C)*D ≤ S.Z N i := by
    have u := mul_le_mul_of_nonneg_left (w i hi).1 (by linarith only [big] : 0 ≤ 8*C)
    linarith only [a.small sm (by linarith only [big,ht]) hi,u,
      mul_le_mul_of_nonneg_right ht (S.positive_d i hi).le]
  · intro i hi
    rw [Sample.scaled_Z,le_div_iff₀ p]
    exact cap i hi
  · intro i hi x hx
    have v := a.data i hi x hx
    have u : C*S.d i ≤ 2*C*D := by
      linarith only [mul_le_mul_of_nonneg_left (w i hi).2 (by linarith only [big] : 0 ≤ C)]
    have low : 0 < (S.scaled p).Z N i := by
      rw [Sample.scaled_Z]
      exact div_pos (a.alt hi) p
    refine ⟨le_rfl,?_,?_,?_⟩
    · change ‖(S.scaled p).W N i‖ ≤ 2*C
      rw [Sample.scaled_W,div_le_iff₀ p]
      exact v.hor.trans u
    · change ‖(S.scaled p).Q i x‖ ≤ 2*C
      rw [Sample.scaled_Q,div_le_iff₀ p]
      exact v.foot.trans u
    · rw [Sample.scaled_u,le_div_iff₀ low,Sample.scaled_Z,← mul_div_assoc,div_le_iff₀ p]
      exact ((le_div_iff₀ (a.alt hi)).mp v.tilt).trans u

theorem normalize (big : 201 ≤ C) (ht : 8*C ≤ H)
    (s : DiameterBand C H S) : Represents (AllHeights (2*C)) S := by
  obtain ⟨⟨sm,N,a⟩,D,p,w⟩ := s
  exact S.represents_inUnits 0 p ⟨N,normalize_at big ht sm a p w⟩

end Voronoi.Exponent.Tall
