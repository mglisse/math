import Voronoi.Span.Between

/-!
# A common uniform price for both local estimates
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry
open Breadth Travel Transverse ContactOrder
open Paths ShortPairs Powers Tickets Needle
variable {M : ℝ}

theorem prices : Uniform (Available (χ:=χ)) (Rate μ 2) := by
  obtain ⟨f,s,y⟩ := Span.single (μ:=μ)
  obtain ⟨g,c,u⟩ := Span.travel (μ:=μ) (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨_,s.add c,?_⟩
  intro h N a₀ S a t n K R e v m
  rw [← e] at a₀
  exact ⟨fun _ j same => (y v _ j same).trans
    (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans a₀)),
    fun _ j _ l => (u v m _ j _ l).trans (Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans a₀))⟩

end
end Voronoi.Span
