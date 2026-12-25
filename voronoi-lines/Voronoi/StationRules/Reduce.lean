import Voronoi.StationRules.Thin
import Voronoi.BroadRows.Samples

/-!
# A reusable single exponential reduction for diameter and width rules
-/

namespace Voronoi.StationRules

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

open Travel.Rules

theorem exposed (d : ℕ) (R₀ : Rule) (cost : ∀ (P : Angles (some d)) (c ε η R : ℝ),
    Ready P c ε η R → Guard.Bound (χ:=some d) (Framed R₀ c R) (Rate .height 1)) :
    Guard.Bound (χ:=some d) R₀.applies (Rate .height 1) := by
  obtain ⟨P,c,ε,η,R,p⟩ := ready d
  have hi := BroadRows.samples (some d) (show 0 < c/64 from div_pos p.setup.pos (by norm_num))
  have lo := thin p.setup (frames p.setup (cost P c ε η R p))
  refine BandCost.pair lo hi ?_
  rintro S ⟨d,h,q,w⟩
  obtain ⟨a,m,b⟩ := measurements q
  have r : Realized R₀ S a (fun i => d i^2/h i) :=
    ⟨d,h,fun _ mi => ⟨(q _ mi).1,(b _ mi).1.symm,rfl⟩,w⟩
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · left
    exact ⟨a,_,m.sub sub,r.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j u
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp u).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub u)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub u)).le

theorem reduce (χ : Option ℕ) (R₀ : Rule) (cost : ∀ {d : ℕ} (P : Angles (some d)) (c ε η R : ℝ),
    Ready P c ε η R → Guard.Bound (χ:=some d) (Framed R₀ c R) (Rate .height 1)) :
    Guard.Bound (χ:=χ) R₀.applies (Rate .height 1) := by
  cases χ with
  | none =>
    obtain ⟨f,v,r⟩ := exposed 0 R₀ cost
    exact ⟨f,v,fun S t => r (ContactOrder.recorded S) t⟩
  | some d => exact exposed d R₀ cost

end
end Voronoi.StationRules
