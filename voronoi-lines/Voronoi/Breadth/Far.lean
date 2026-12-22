import Voronoi.Breadth.Pressure
import Voronoi.Bundle.Relative

/-!
# A chord across the bundle starting at any contact
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

def BroadAt {α : Type} (L : α → Site R3) (τ : ℝ) (i : Finset α) (X : R3) (d : ℝ) :=
  ∃ x ∈ i, ∃ y ∈ i, τ*d ≤ ‖(L x).residual ((L y).foot X)‖

def Spread (S : Sample R3 χ) (τ : ℝ) :=
  ∀ i ∈ S.M, BroadAt S.L τ i (S.X i) (S.d i)

def Aligned (S : Sample R3 χ) (c : ℝ) :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j, ‖(S.L x).u-(S.L y).u‖ ≤ c

def Far (S : Sample R3 χ) (c : ℝ) :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∃ y ∈ i, 100*c*S.d i ≤ ‖S.Q i y-S.Q i x‖ ∧
    ∀ j ∈ S.M, ∀ v ∈ j,
      |inner ℝ (S.L v).u (Frame.direction (S.Q i y-S.Q i x))| ≤ 1-100*c

private theorem transverse (n : ‖N‖ = 1) (pd : 0 < d) (p : 0 < τ)
    (a : 1000*c ≤ τ^2) (u : ‖Q‖ ≤ d) (t : τ*d ≤ 2*‖Height.h N Q‖) :
    |inner ℝ N (Frame.direction Q)| ≤ 1-101*c := by
  have v := Height.h_bound n Q
  have pos : 0 < ‖Q‖ := by linarith only [v,t,mul_pos p pd]
  have r : τ ≤ 2*‖Height.h N (Frame.direction Q)‖ := by
    apply le_of_mul_le_mul_right _ pos
    have e : ‖Height.h N Q‖ = ‖Q‖*‖Height.h N (Frame.direction Q)‖ := by
      conv_lhs => rw [Frame.dir_eq pos,map_smul,norm_smul,Real.norm_of_nonneg pos.le]
    linarith only [t,mul_le_mul_of_nonneg_left u p.le,e]
  have e := Height.normSq n (Frame.direction Q)
  rw [Frame.dir_unit pos,Height.alt,← sq_abs (inner ℝ N _)] at e
  have k := pow_le_pow_left₀ p.le r 2
  linarith only [sq_nonneg (1-|inner ℝ N (Frame.direction Q)|),e,k,a,
    sq_nonneg τ]

theorem far (h : Spread S τ) (g : Aligned S c) (p : 0 < τ)
    (pc : 0 < c) (a : 1000*c ≤ τ^2) (b : 200*c ≤ τ) : Far S c := by
  intro i m x hx
  obtain ⟨l,u,k,v,r⟩ := h i m
  have t : τ*S.d i ≤ ‖Height.h (S.L l).u (S.Q i k-S.Q i l)‖ := by
    change _ ≤ ‖Height.h (S.L l).u ((S.L k).foot _-(S.L l).foot _)‖
    rw [Bundle.residual]
    exact r
  let A := Height.h (S.L l).u
  have w : ∃ y ∈ i, τ*S.d i ≤ 2*‖A (S.Q i y-S.Q i x)‖ := by
    have e := norm_sub_le (A (S.Q i k-S.Q i x)) (A (S.Q i l-S.Q i x))
    rw [← map_sub,sub_sub_sub_cancel_right] at e
    change τ*S.d i ≤ ‖A _‖ at t
    rcases le_total ‖A (S.Q i k-S.Q i x)‖ ‖A (S.Q i l-S.Q i x)‖ with q|q
    · exact ⟨l,u,by linarith only [t,e,q]⟩
    exact ⟨k,v,by linarith only [t,e,q]⟩
  obtain ⟨y,hy,z⟩ := w
  have pd := S.positive_d _ m
  have n : ‖S.Q i y-S.Q i x‖ ≤ S.d i := by
    rw [← dist_eq_norm]; exact (S.s.mark _ m).spread _ hy _ hx
  have d : 100*c*S.d i ≤ ‖S.Q i y-S.Q i x‖ := by
    have e : ‖A _‖ ≤ ‖S.Q i y-S.Q i x‖ := Height.h_bound (S.L l).unit _
    linarith only [z,e,mul_le_mul_of_nonneg_right b pd.le]
  refine ⟨y,hy,d,?_⟩
  intro j n₀ k₀ h₀
  have t := transverse (S.L l).unit pd p a n z
  have e := abs_real_inner_le_norm ((S.L k₀).u-(S.L l).u) (Frame.direction (S.Q i y-S.Q i x))
  rw [inner_sub_left,Frame.dir_unit (lt_of_lt_of_le (by positivity) d),mul_one] at e
  linarith only [t,e,g _ n₀ _ h₀ _ m _ u,abs_sub_abs_le_abs_sub
    (inner ℝ (S.L k₀).u (Frame.direction (S.Q i y-S.Q i x)))
    (inner ℝ (S.L l).u (Frame.direction (S.Q i y-S.Q i x)))]

end
end Voronoi.Breadth
