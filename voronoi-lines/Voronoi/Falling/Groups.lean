import Voronoi.Falling.Roots
import Voronoi.Falling.Ordinary

/-!
# Diameter gaps and the gap from one pressure to the next diameter
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def enlargement (η : ℝ) := 1000000/η
def cost (η J : ℝ) := 10000000000000000*J*(enlargement η)^2

theorem large (b : Setup c ε η J) : 1 ≤ enlargement η := by
  rw [enlargement,le_div_iff₀ b.ph]
  linarith only [b.hc]

theorem cost_pos (b : Setup c ε η J) : 0 < cost η J := by
  have e := lt_of_lt_of_le zero_lt_one (large b)
  have f := b.jp
  unfold cost
  positivity

structure Groups (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h g : Finset S.label → ℝ) : Prop
    extends Rows S c ε η J a t h where
  pd : 0 < δ
  low : δ ≤ η
  tiny : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j → 1000000*S.d i ≤ δ*S.d j
  cross : ∀ i ∈ S.M, ∀ j ∈ S.M, g i < g j → cost η J*t i ≤ δ*S.d j

namespace Groups
variable (b : Groups S c ε η J δ a t h g)
include b

theorem first (mi : i ∈ S.M) (mj : j ∈ S.M) (e : g i < g j) :
    10000000000000000*J*t i ≤ δ*S.d j := by
  have r := b.setup.jp
  have p := b.pt _ mi
  refine le_trans ?_ (b.cross _ mi _ mj e)
  unfold cost
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (large b.setup))) p.le

theorem second (mi : i ∈ S.M) (mj : j ∈ S.M) (e : g i < g j) :
    10000000000*(enlargement η)^2*t i ≤ δ*S.d j := by
  refine le_trans ?_ (b.cross _ mi _ mj e)
  unfold cost
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [b.setup.high]) (sq_nonneg _)) (b.pt _ mi).le

theorem ordinary : Ordinary S c ε η J δ a t g :=
  ⟨b.toGroup,b.setup,b.choice,b.pd,b.low,b.tiny,fun _ mi _ mj => b.first mi mj⟩

theorem big (mi : i ∈ S.M) (mj : j ∈ S.M) (e : g i < g j) :
    4*S.d i ≤ S.d j := by
  exact b.ordinary.big mi mj e

theorem jump (mi : i ∈ S.M) (mj : j ∈ S.M) (e : g i < g j) :
    Scales.Jump η (t i/2) (t j/2) := by
  unfold Scales.Jump Scales.meshSize
  linarith only [b.first mi mj e,mul_le_mul_of_nonneg_right b.setup.high (b.pt _ mi).le,
    b.pt _ mi,mul_le_mul_of_nonneg_right b.low (S.positive_d _ mj).le,
    mul_le_mul_of_nonneg_left (b.toRows.strong mj) b.setup.ph.le]

theorem jump_d (mi : i ∈ S.M) (mj : j ∈ S.M) (e : g i < g j) :
    Scales.Jump η (S.d i/1000) (S.d j/1000) := by
  unfold Scales.Jump Scales.meshSize
  linarith only [b.first mi mj e,mul_le_mul_of_nonneg_right b.setup.high (b.pt _ mi).le,
    b.pt _ mi,mul_le_mul_of_nonneg_right b.low (S.positive_d _ mj).le,b.toRows.strong mi]

end Groups

end
end Voronoi.Falling
