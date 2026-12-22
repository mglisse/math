import Voronoi.Plateaus.Selection
import Voronoi.Plateaus
import Voronoi.Travel.Caps

/-!
# Paths to marks in strictly earlier pressure ranges
-/

namespace Voronoi.Windows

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

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
structure Data (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h : Finset S.label → ℝ) : Prop
    extends Plateaus.Passage S c ε η J δ a t h where
  time : ∀ i ∈ S.M, ∀ j ∈ S.M, h i < h j →
    10000000000000000*J*t i ≤ δ*t j

namespace Data
variable (p : Data S c ε η J δ a t h)
include p

theorem sub (b : I ⊆ S.M) : Data (S.within I b) c ε η J δ a t h :=
  ⟨p.toPassage.sub b,fun _ l _ m => p.time _ (b l) _ (b m)⟩

theorem jump (mi : i ∈ S.M) (mj : j ∈ S.M) (e : h i < h j) :
    Scales.Jump η (t i/2) (t j/2) := p.jump_of mi mj (p.time _ mi _ mj e)

end Data

structure Kept (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h : Finset S.label → ℝ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ) : Prop
    extends Data S c ε η J δ a t h, Plateaus.Selection S η δ t h I root n

namespace Kept
variable (p : Kept S c ε η J δ a t h I root n)
include p

theorem short (m : i ∈ I) (ne : i ≠ root i) :
    S.d i ≤ η/100000*S.d (root i) := by
  have g := (p.rise _ (p.inside m) _ (p.mem m) (p.smaller m ne)).1
  linarith only [p.tiny (p.inside m) (p.mem m) g,S.positive_d _ (p.inside m),
    mul_le_mul_of_nonneg_right p.low (S.positive_d _ (p.mem m)).le]

theorem apart (mi : i ∈ I) (mj : j ∈ I) (band : Guard.band S i = Guard.band S j)
    (order : h (root i) < h (root j)) (low : h i < h (root j))
    (xi : x ∈ i) (xj : x ∈ j) :
    J*S.d (root i) ≤ ‖S.Q i x-S.Q j x‖ ∨
    J*(t (root i)/2) ≤ S.r i*‖normal S i x-normal S j x‖ := by
  have f := p.mem mi
  have g := p.mem mj
  have gap := (p.rise _ f _ g order).1
  refine p.toSelection.separate mi mj band gap low (p.rise _ (p.inside mi) _ g low).1 xi xj ?_ ?_
  · have v := p.length _ f _ g gap
    unfold FixedWidth.fraction at v
    linarith only [mul_pos p.setup.jp (S.positive_d _ f),v,
      mul_le_mul_of_nonneg_right p.setup.hc (mul_pos p.pd (S.positive_d _ g)).le]
  linarith only [mul_pos p.setup.jp (p.pt _ f),p.time _ f _ g order]

end Kept

theorem keep (p : Data S c ε η J (unitCost η (levels S.n)) a t h) :
    ∃ I root, S.M.card ≤ 2*I.card ∧
      Kept S c ε η J (unitCost η (levels S.n)) a t h I root (levels S.n) := by
  obtain ⟨I,r,b,v⟩ := Plateaus.select S t h p.setup.ph
  exact ⟨I,r,b,p,v⟩

end
end Voronoi.Windows
