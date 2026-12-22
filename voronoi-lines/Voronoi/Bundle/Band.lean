import Voronoi.Bundle.Fixed
import Voronoi.Bundle.Pick

/-!
# Leaving the two ends of a band unused
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- A fixed range of stretched diameters. After choosing the origin
for the ordinary diameter test, all offsets are bounded in units h. -/
structure Band (c θ h : ℝ) (S : Sample R3 χ) : Prop where
  positive : 0 < h
  pt : 0 < θ
  step : 2*θ ≤ c
  length : ∀ i ∈ S.M, 201*S.d i < S.r i
  spread : ∀ i ∈ S.M, θ*S.d i ≤ h
  width : ∀ i ∈ S.M, c*h ≤ S.d i
  offsets : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).p‖ ≤ h
  turn : ∀ ⦃i x y⦄, S.Hit i x y → ‖(S.L y).u-(S.L x).u‖ ≤ θ
  across : ∀ ⦃i x y⦄, S.Hit i x y →
    2*c*h ≤ ‖(S.L x).p-(S.L y).p‖+402*θ*S.d i

structure Gap (c δ R K : ℝ) : Prop where
  pc : 0 < c
  cap : c ≤ 1
  pd : 0 < δ
  high : 100*201 ≤ c^2/10*K
  jump : R ≤ c*K
  upper : 402 ≤ δ*c^3*K
  tiny : 10 ≤ c^2*K
  lower : 402+2*turnCost c ≤ c*K

theorem get_gap (a : 0 < c) (b : c ≤ 1) (p : 0 < δ) (R : ℝ) :
    ∃ K, Gap c δ R K := by
  let k := (100:ℝ)*201/(c^2/10)
  let t := 402/(δ*c^3)
  let u := 10/c^2
  let v := (402+2*turnCost c)/c
  refine ⟨max k (max (R/c) (max t (max u v))),a,b,p,?_,?_,?_,?_,?_⟩
  · rw [mul_comm (c^2/10),← div_le_iff₀ (by positivity)]
    exact le_max_left _ _
  · rw [mul_comm c,← div_le_iff₀ a]
    exact le_max_of_le_right (le_max_left _ _)
  · rw [mul_comm (δ*c^3),← div_le_iff₀ (by positivity)]
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · rw [mul_comm (c^2),← div_le_iff₀ (by positivity)]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  rw [mul_comm c,← div_le_iff₀ a]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

namespace Band
variable (p : Band c θ h S) (d₀ : Gap c δ R K) {A₀ : Series S S.d (n+2) K}
include p d₀

theorem low (t : Fin n) (m₀ : i ∈ A₀.part (innerStep t)) :
    h ≤ c/10*S.d i ∧ 402*h ≤ δ*c^2*S.d i := by
  obtain ⟨j,l⟩ := A₀.full 0
  have g := A₀.gaps (before t) _ l _ m₀
  have w := p.width _ (A₀.sub 0 l)
  have pd := S.positive_d _ (A₀.sub 0 l)
  constructor
  · apply le_of_mul_le_mul_left _ d₀.pc
    linarith only [w,mul_le_mul_of_nonneg_right d₀.tiny pd.le,
      mul_le_mul_of_nonneg_left (mul_lt_mul_of_pos_left g d₀.pc).le d₀.pc.le]
  have z := mul_lt_mul_of_pos_left g (mul_pos d₀.pd (pow_pos d₀.pc 3))
  apply le_of_mul_le_mul_left _ d₀.pc
  linarith only [z,w,mul_le_mul_of_nonneg_right d₀.upper pd.le]

theorem high (t : Fin n) (m₀ : i ∈ A₀.part (innerStep t)) :
    402*θ*S.d i ≤ c*h ∧ Fine S c θ h i := by
  obtain ⟨j,l⟩ := A₀.full (Fin.last (n+1))
  have g := A₀.gaps (after t) _ m₀ _ l
  have pd := S.positive_d _ (A₀.sub _ m₀)
  have z := p.spread _ (A₀.sub _ l)
  have a := mul_le_mul_of_nonneg_right d₀.lower (mul_pos p.pt pd).le
  have b := mul_le_mul_of_nonneg_left ((mul_lt_mul_of_pos_left g p.pt).le.trans z) d₀.pc.le
  unfold Fine
  constructor <;> linarith only [a,b,mul_pos (turn_pos d₀.pc) (mul_pos p.pt pd),mul_pos p.pt pd]

end Band

end
end Voronoi.Bundle
