import Voronoi.FixedWidth.Length

/-!
# Gaps between diameter scales and between width ranges
-/

namespace Voronoi.Plateaus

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

variable {root : Finset S.label → Finset S.label}
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

structure Passage (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h : Finset S.label → ℝ) : Prop
    extends Group S c J a t where
  setup : Setup c ε η J
  choice : 128000000*c ≤ 1
  pd : 0 < δ
  low : δ ≤ η
  pos : ∀ i ∈ S.M, 0 < h i
  length : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j →
    10000000000000000*J*S.d i ≤ η*(FixedWidth.fraction δ*S.d j)
  rise : ∀ i ∈ S.M, ∀ j ∈ S.M, h i < h j →
    2*S.d i ≤ S.d j ∧ 1000000*(a i*S.d i) ≤ δ*(a j*S.d j)

namespace Passage
variable (p : Passage S c ε η J δ a t h)
include p

theorem sub (b : I ⊆ S.M) : Passage (S.within I b) c ε η J δ a t h :=
  ⟨p.toGroup.sub b,p.setup,p.choice,p.pd,p.low,fun _ l => p.pos _ (b l),
    fun _ l _ m => p.length _ (b l) _ (b m),
    fun _ l _ m => p.rise _ (b l) _ (b m)⟩

theorem mono (mi : i ∈ S.M) (mj : j ∈ S.M) (e : S.d i ≤ S.d j) : h i ≤ h j := by
  by_contra! deny
  linarith only [(p.rise _ mj _ mi deny).1,e,S.positive_d _ mi]

theorem tiny (mi : i ∈ S.M) (mj : j ∈ S.M) (e : 2*S.d i ≤ S.d j) :
    1000000*S.d i ≤ δ*S.d j := by
  have v := p.length _ mi _ mj e
  unfold FixedWidth.fraction at v
  linarith only [v,mul_le_mul_of_nonneg_right p.setup.hc (mul_pos p.pd (S.positive_d _ mj)).le,
    mul_le_mul_of_nonneg_right p.setup.high (S.positive_d _ mi).le,S.positive_d _ mi]

theorem allowance : Allowance S 2 δ a t :=
  ⟨p.pd,p.pa,p.size,fun _ _ _ l _ => by linarith only [p.small _ l,p.setup.tiny],
    fun _ _ m l => p.tiny m l⟩

theorem across (mi : i ∈ S.M) (mj : j ∈ S.M) (u : h i < h j) (hx : x ∈ i) (hy : y ∈ i) :
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ ε/100000*a j*S.d j := by
  refine (p.toMeasurements.across mi hx hy).trans ?_
  have d := mul_pos (p.pa _ mj) (S.positive_d _ mj)
  linarith only [(p.rise _ mi _ mj u).2,
    mul_le_mul_of_nonneg_right (p.low.trans p.setup.eh) d.le,mul_pos p.setup.pe d]

theorem jump_of (mi : i ∈ S.M) (mj : j ∈ S.M) (e : 10000000000000000*J*t i ≤ δ*t j) :
    Scales.Jump η (t i/2) (t j/2) := by
  unfold Scales.Jump Scales.meshSize
  linarith only [e,mul_le_mul_of_nonneg_right p.setup.high (p.pt _ mi).le,
    p.pt _ mi,mul_le_mul_of_nonneg_right p.low (p.pt _ mj).le]

theorem strong (mi : i ∈ S.M) : 32000*S.d i ≤ t i/2 := by
  rw [p.size _ mi]
  have b : 64000*a i ≤ 1 := by linarith only [p.small _ mi,p.setup.tiny]
  linarith only [mul_le_mul_of_nonneg_left b (p.pt _ mi).le]

end Passage

structure Data (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h : Finset S.label → ℝ) : Prop
    extends Passage S c ε η J δ a t h where
  width : ∀ i ∈ S.M, h i ≤ a i*S.d i ∧ a i*S.d i ≤ 2*h i
  time : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j →
    10000000000000000*J*t i ≤ δ*t j

namespace Data
variable (p : Data S c ε η J δ a t h)
include p

theorem sub (b : I ⊆ S.M) : Data (S.within I b) c ε η J δ a t h :=
  ⟨p.toPassage.sub b,fun _ l => p.width _ (b l),fun _ l _ m => p.time _ (b l) _ (b m)⟩

theorem jump (mi : i ∈ S.M) (mj : j ∈ S.M) (e : 2*S.d i ≤ S.d j) :
    Scales.Jump η (t i/2) (t j/2) := p.jump_of mi mj (p.time _ mi _ mj e)

end Data

end
end Voronoi.Plateaus
