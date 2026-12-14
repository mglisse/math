import Voronoi.Exponent.AxisData

/-!
# Centers near the axis in (26)

When the height increases, the distant supporter forces diameter
growth. A small foot in the next block forces angular growth. For
the other endpoint use an occurrence of the very same pair, bounding
its perpendicular offset and the vertical difference of the offsets.
-/

namespace Voronoi.Exponent.Nearest

open Finset Height Polar
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {C H δ γ K M c : ℝ} {N : E}
variable {i j : Finset S.label} {x y : S.label}

def CloseAxis (S : Sample E χ) (N : E) (c : ℝ) :=
  ∀ i ∈ S.M, ‖S.W N i‖ ≤ c*S.d i

def SomeSmall (S : Sample E χ) (γ : ℝ) :=
  ∀ i ∈ S.M, ∃ x ∈ i, ‖S.Q i x‖ ≤ γ*S.d i

theorem CloseAxis.sub {U : Finset (Finset S.label)} (a : CloseAxis S N c) (h : U ⊆ S.M) :
    CloseAxis (S.within U h) N c := fun _ hi => a _ (h hi)

theorem SomeSmall.sub {U : Finset (Finset S.label)} (a : SomeSmall S γ) (h : U ⊆ S.M) :
    SomeSmall (S.within U h) γ := fun _ hi => a _ (h hi)

namespace Axis

variable (a : Axis S N C)
include a

theorem narrow (near : CloseAxis S N c) (tiny : c ≤ 1/100) (hi : i ∈ S.M) :
    100*S.Z N i*‖S.V N i‖ ≤ S.d i := by
  rw [Sample.view_size (a.alt hi),Sample.beta,mul_assoc,mul_div_cancel₀ _ (a.alt hi).ne']
  linarith only [near _ hi,mul_le_mul_of_nonneg_right tiny (S.positive_d i hi).le]

theorem grow (near : CloseAxis S N c) (tiny : c ≤ 1/100) (foot : SomeSmall S γ)
    (pm : 2 ≤ M) (small : 100*M*γ ≤ 1) (hi : i ∈ S.M) (hj : j ∈ S.M)
    (gap : M*S.Z N i ≤ S.Z N j) : M*S.d i < S.d j := by
  obtain ⟨x,hx,r⟩ := Sample.far hi
  obtain ⟨y,hy,t⟩ := foot j hj
  refine Pressure.diameter_growth _ _ _ _ (a.alt hi) pm gap (S.positive_d i hi) r ?_
    (a.narrow near tiny hi) (a.narrow near tiny hj) (a.pressure hi hx hj hy)
  have p := mul_le_mul_of_nonneg_left t (by linarith only [pm] : 0 ≤ 100*M)
  linarith only [p,mul_le_mul_of_nonneg_right small (S.positive_d j hj).le]

theorem view_gain (near : CloseAxis S N c) (tiny : c ≤ 1/100)
    (hi : i ∈ S.M) (hj : j ∈ S.M) (gap : 2*S.Z N i ≤ S.Z N j)
    (hy : y ∈ j) (small : ‖S.Q j y‖ ≤ S.d i/100) :
    9*β S N i ≤ β S N j ∧ 9/100*(S.d i/S.Z N i) ≤ β S N j := by
  obtain ⟨x,hx,r⟩ := Sample.far hi
  have p := a.alt hi
  have u : ‖S.V N i‖ ≤ S.d i/S.Z N i/100 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),le_div_iff₀ p]
    linarith only [a.narrow near tiny hi]
  rw [← Sample.view_size (a.alt hi),← Sample.view_size (a.alt hj)]
  exact Pressure.angle_growth _ _ _ _ p gap (S.positive_d _ hi) r small u
    (a.pressure hi hx hj hy)

theorem other_square (big : 1 ≤ C) (a₀ : S.Hit i x y) (a₁ : S.Hit j x y)
    (gap : 2*S.Z N i ≤ S.Z N j) (low : ‖S.Q j x‖ ≤ S.d i/100)
    (gain : 9/100*(S.d i/S.Z N i) ≤ β S N j) :
    (S.Z N j/S.Z N i)*‖S.Q j y‖^2 ≤ 2080*(3*C^2)^2*‖S.W N j‖^2 := by
  let R := S.Z N j/S.Z N i
  have pi := a.alt a₀.mem
  have pj := a.alt a₁.mem
  have pd := S.positive_d i a₀.mem
  have gr : 1 ≤ R := (le_div_iff₀ pi).mpr (by linarith only [gap,pi])
  have view : R*S.d i ≤ 20*‖S.W N j‖ := by
    rw [Sample.beta,le_div_iff₀ pj] at gain
    have e : R*S.d i = S.d i/S.Z N i*S.Z N j := by unfold R; ring
    rw [e]
    linarith only [gain,norm_nonneg (S.W N j)]
  have price : C ≤ 3*C^2 := by nlinarith
  have bound := mul_le_mul_of_nonneg_right price pd.le
  have zbd : S.Z N j*(z N (S.L x).p - z N (S.L y).p) ≤ 3*C^2*S.d i^2*R := by
    have u := mul_le_mul_of_nonneg_left ((abs_le.mp (a.offset_gap a₀)).2) pj.le
    refine u.trans_eq ?_
    unfold R
    ring
  exact Pressure.second_foot_small pd (big.trans price) gr view
    (Pressure.later_foot_bound _ _ _
      (by rw [abs_of_nonneg (norm_nonneg _)]; linarith only [low,pd])
      ((a.data _ a₀.mem _ a₀.left).base.trans bound)
      ((a.data _ a₀.mem _ a₀.right).base.trans bound) zbd (Sample.tie_norm a₁ N))

theorem endpoint_bound (big : 1 ≤ C) (pd : 0 < δ)
    (enough : 2080*(3*C^2)^2 ≤ δ^2*K)
    (a₀ : S.Hit i x y) (a₁ : S.Hit j x y)
    (pk : 2 ≤ K) (gap : K*S.Z N i ≤ S.Z N j) (low : ‖S.Q j x‖ ≤ S.d i/100)
    (gain : 9/100*(S.d i/S.Z N i) ≤ β S N j) :
    0 < β S N j ∧ ∀ z, z = x ∨ z = y → ‖S.Q j z‖ ≤ δ*‖S.W N j‖ := by
  have pi := a.alt a₀.mem
  have d := S.positive_d i a₀.mem
  have k := (mul_le_mul_of_nonneg_right pk pi.le).trans gap
  have hi := a.other_square big a₀ a₁ k low gain
  have pos : 0 < β S N j :=
    (mul_pos (by norm_num : (0:ℝ) < 9/100) (div_pos d pi)).trans_le gain
  have step (z : S.label) (u : S.Z N j/S.Z N i*‖S.Q j z‖^2 ≤
      2080*(3*C^2)^2*‖S.W N j‖^2) : ‖S.Q j z‖ ≤ δ*‖S.W N j‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg pd.le (norm_nonneg _))
    apply (mul_le_mul_iff_right₀ (by linarith only [pk] : 0 < K)).mp
    rw [mul_pow]
    have r := mul_le_mul_of_nonneg_right ((le_div_iff₀ pi).mpr gap) (sq_nonneg ‖S.Q j z‖)
    linarith only [r,u,mul_le_mul_of_nonneg_right enough (sq_nonneg ‖S.W N j‖)]
  have yb := step y hi
  refine ⟨pos,?_⟩
  intro z hz
  rcases hz with rfl|rfl
  · rcases le_total ‖S.Q j z‖ ‖S.Q j y‖ with a|h
    · exact a.trans yb
    · exact step z (a.other_square big a₀.symm a₁.symm k (h.trans low) gain)
  · exact yb

end Axis
end Voronoi.Exponent.Nearest
