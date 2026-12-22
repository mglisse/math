import Voronoi.Paths.Measurements

/-!
# Large simultaneous gaps at the three scales
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

/-- The budget used by one step of the expansion. -/
def unitCost (η : ℝ) (n : ℕ) := η / (1000000*n)

structure Gap (S : Sample R3 χ) (K J δ : ℝ) (a t : Finset S.label → ℝ) : Prop where
  pd : 0 < δ
  length : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j →
    10000000000000000*J*S.d i ≤ δ*S.d j
  width : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j →
    10000000000000000*J*(a i*S.d i) ≤ δ*(a j*S.d j)
  time : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j →
    10000000000000000*J*t i ≤ δ*t j

structure Room (S : Sample R3 χ) (K c ε η J δ : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Group S c J a t, Gap S K J δ a t where
  setup : Setup c ε η J
  pk : 2 ≤ K
  smallCost : δ ≤ η
  choice : 128000000*c ≤ 1

namespace Room
variable (p : Room S K c ε η J δ a t)
include p

theorem unit (mi : i ∈ S.M) : a i ≤ 1 := by
  linarith only [p.small _ mi,p.setup.tiny]

theorem tiny (mi : i ∈ S.M) (mk : k ∈ S.M) (l : K*S.d i ≤ S.d k) :
    1000000*S.d i ≤ δ*S.d k ∧ 1000000*(a i*S.d i) ≤ δ*(a k*S.d k) := by
  have d := S.positive_d _ mi
  have b := mul_pos (p.pa _ mi) d
  constructor
  · linarith only [p.length _ mi _ mk l,mul_le_mul_of_nonneg_right p.setup.high d.le,d]
  linarith only [p.width _ mi _ mk l,mul_le_mul_of_nonneg_right p.setup.high b.le,b]

theorem jump (mi : i ∈ S.M) (mk : k ∈ S.M) (l : K*S.d i ≤ S.d k) :
    Scales.Jump η (t i/2) (t k/2) := by
  unfold Scales.Jump Scales.meshSize
  linarith only [p.time _ mi _ mk l,
    mul_le_mul_of_nonneg_right p.setup.high (p.pt _ mi).le,p.pt _ mi,
    mul_le_mul_of_nonneg_right p.smallCost (p.pt _ mk).le]

theorem step (mi : i ∈ S.M) (mk : k ∈ S.M) (l : K*S.d i ≤ S.d k)
    (x₀ : (i,x) ∈ C₀) (hx : x ∈ i) (hy : y ∈ i) :
    Span S C₀ (a k) (δ/2*S.d k) (S.Q i x) (S.Q i y) := by
  obtain ⟨d,b⟩ := p.tiny mi mk l
  have u := S.positive_d _ mi
  refine Span.project x₀ ?_ ?_
  · rw [norm_sub_rev]
    rw [← dist_eq_norm]
    exact ((ordinary S).spread _ mi _ hx _ hy).trans (by linarith only [u,d])
  refine (p.toMeasurements.across mi hx hy).trans ?_
  linarith only [b,mul_pos (p.pa _ mi) u]

end Room

/-- Cost estimates needed by the induction on a path. Only the starting
mark of a nonempty path needs the upper bound on the transverse unit. -/
structure Allowance (S : Sample R3 χ) (K δ : ℝ) (a t : Finset S.label → ℝ) : Prop where
  pd : 0 < δ
  pa : ∀ i ∈ S.M, 0 < a i
  size : ∀ i ∈ S.M, S.d i = t i*a i
  unit : ∀ ⦃i k⦄, i ∈ S.M → k ∈ S.M → K*S.d i ≤ S.d k → a k ≤ 1
  tiny : ∀ ⦃i k⦄, i ∈ S.M → k ∈ S.M → K*S.d i ≤ S.d k → 1000000*S.d i ≤ δ*S.d k

structure PathData (S : Sample R3 χ) (K δ : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Allowance S K δ a t where
  step : ∀ ⦃i k⦄, i ∈ S.M → k ∈ S.M → Guard.band S i = Guard.band S k → K*S.d i ≤ S.d k →
    ∀ ⦃x y C₀⦄, (i,x) ∈ C₀ → x ∈ i → y ∈ i →
      Span S C₀ (a k) (δ/2*S.d k) (S.Q i x) (S.Q i y)

theorem Room.steps (p : Room S K c ε η J δ a t) : PathData S K δ a t :=
  ⟨⟨p.pd,p.pa,p.size,fun _ _ _ m _ => p.unit m,fun _ _ l m g => (p.tiny l m g).1⟩,
    fun _ _ l m _ g _ _ _ => p.step l m g⟩

structure Link (S : Sample R3 χ) (K δ : ℝ) (t : Finset S.label → ℝ)
    (k i j : Finset S.label) : Prop where
  first : i ∈ S.M
  last : j ∈ S.M
  band : Guard.band S j = Guard.band S k
  small : K*S.d j ≤ S.d k
  along : ∃ x ∈ i, x ∈ j ∧
    2*‖S.Q j x-S.Q i x‖ ≤ δ*S.d k ∧
    128*S.r k*‖normal S j x-normal S i x‖ ≤ δ*t k

end
end Voronoi.Paths
