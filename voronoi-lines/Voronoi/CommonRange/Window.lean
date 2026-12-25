import Voronoi.FreeTravel.Cost
import Voronoi.DiameterBand.Sets

/-!
# Closing the gap between the common length and the largest diameter
-/

namespace Voronoi.CommonRange

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}
variable {a t : Finset S.label → ℝ}

def Window (K : ℝ) (S : Sample R3 χ) :=
  ∃ a t H, Paths.Measurements S a t ∧ 0 < H ∧ ∀ i ∈ S.M, S.d i ≤ K*H ∧ H ≤ t i

theorem window (χ : Option ℕ) (pk : 0 < K) :
    Guard.Bound (χ:=χ) (Window K) (Rate .height 1) := by
  suffices ∀ d : ℕ, Guard.Bound (χ:=some d) (Window K) (Rate .height 1) by
    cases χ with
    | none =>
      obtain ⟨f,u,v⟩ := this 0
      refine ⟨f,u,?_⟩
      rintro S ⟨a,t,H,y,p,e⟩
      exact v (recorded S) ⟨a,t,H,⟨y.pa,y.pt,y.size,y.band⟩,p,e⟩
    | some d => exact this d
  intro d
  obtain ⟨B,h,v⟩ := FreeTravel.cost d
  have pb := zero_lt_one.trans_le h
  refine BandCost.pair v (DiameterBand.wide (some d) (mul_pos pk pb)) ?_
  rintro S ⟨a,t,H,y,p,e⟩
  let z := fun i => decide (B*S.d i ≤ H)
  refine ⟨z,?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases u : z i = true
  · left
    refine ⟨a,t,H,y.sub sub,p,?_⟩
    intro j m
    exact ⟨of_decide_eq_true ((mem_fiber.mp m).2.trans u),(e _ (sub m)).2⟩
  right
  refine ⟨H/B,?_⟩
  intro j m
  have r : ¬ B*S.d j ≤ H := fun h => u ((mem_fiber.mp m).2.symm.trans (decide_eq_true h))
  change H/B ≤ S.d j ∧ S.d j ≤ K*B*(H/B)
  rw [mul_assoc,mul_div_cancel₀ _ pb.ne']
  exact ⟨(div_le_iff₀' pb).mpr (lt_of_not_ge r).le,(e _ (sub m)).1⟩

end
end Voronoi.CommonRange
