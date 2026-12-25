import Voronoi.Gate.Goal
import Voronoi.CommonRange.Travel
import Voronoi.RadiusBand.Samples

/-!
# Counting within a band of radii or a common travel range
-/

namespace Voronoi.GateLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I I₁ : Finset (Finset S.label)} {r₁' : Finset S.label → s.Cell}
variable {K₀ D₂ n₀ : ℕ} {name : Finset S.label → ℕ} {best : Finset S.label → Finset S.label}

theorem prices (χ : Option ℕ) :
    Needle.Uniform (Needle.Available (χ:=χ)) (Rate .height 1) := by
  obtain ⟨f,s,y⟩ := RadiusBand.samples χ
  obtain ⟨g,c,u⟩ := CommonRange.travel χ (by norm_num : (0:ℝ) < 2)
  refine ⟨_,s.add c,?_⟩
  intro h N a₀ S a t n K R e v m
  rw [← e] at a₀
  refine ⟨?_,fun I j T l => (u m I j T l).trans (Nat.mul_le_mul (v.support_le j)
    ((Nat.le_add_left ..).trans a₀))⟩
  intro I j same
  rcases I.eq_empty_or_nonempty with z|⟨i,b⟩
  · simp [z]
  have p : 0 < (2:ℝ)^(Guard.band S i) := by positivity
  have t := y (S.within I j) p (fun k a => Dyadic.band (S.positive_r _ (j a)) (same k a i b))
  exact t.trans (Nat.mul_le_mul (v.support_le j) ((Nat.le_add_right ..).trans a₀))

end
end Voronoi.GateLists
