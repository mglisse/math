import Voronoi.SlideRows.Distance

/-!
# Passing from fine cell radii to distances from the anchor
-/

namespace Voronoi.SlideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {u₀ : Z → Fin n} {u₁ : Fin b → Z → Fin n}
variable {Y : Z → R3} {T : Table S Z b} {r₁ : Fin b → Z → ℝ}

structure Setup (G ε : ℝ) : Prop where
  big : 256 ≤ G
  pos : 0 < ε
  margin : 10^23+1 ≤ ε/16*G

theorem setup (p : 0 < ε) : ∃ G D, Setup G ε ∧ RankRows.Setup R3 D (10^23) (RankRows.gapSize (10^23) G) := by
  let G := max 256 ((10^23+1)/(ε/16))
  have g : 256 ≤ G := le_max_left ..
  obtain ⟨D,s⟩ := RankRows.setup (by norm_num : (1:ℝ) ≤ 10^23) (by linarith only [g] : 1 ≤ G)
  exact ⟨G,D,⟨g,p,(div_le_iff₀' (by positivity : 0 < ε/16)).mp (le_max_right ..)⟩,s⟩

theorem transfer {a t c r s : ℝ} (p : Setup G ε) (x : a ≤ 10^23*r+c)
    (y : s ≤ t) (b : G*c ≤ s) (g : G*r ≤ s) (h : 0 ≤ s) : a ≤ ε/16*t := by
  have k := mul_le_mul_of_nonneg_right p.margin h
  have y' := mul_le_mul_of_nonneg_left y
    (mul_nonneg (by linarith only [p.big] : 0 ≤ G) (by linarith only [p.pos] : 0 ≤ ε/16))
  apply le_of_mul_le_mul_left _ (by linarith only [p.big] : 0 < G)
  linarith only [k,y',b,g,mul_le_mul_of_nonneg_left x (by linarith only [p.big] : 0 ≤ G)]

end
end Voronoi.SlideRows
