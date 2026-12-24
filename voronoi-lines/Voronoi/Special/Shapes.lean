import Voronoi.Breadths.Count
import Voronoi.SoftTests.Count

/-!
# Two ways of controlling a mark independently of other marks
-/

namespace Voronoi.Special

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Rate)
attribute [local instance] Exposure.geometry

def Shape (K : ℝ) (S : Sample R3 χ) (i : Finset S.label) :=
  S.d i ≤ K * Visits.width S i i ∨ (Soft.Large S K i ∧ Clusters.Shape S K i)

theorem shapes (pk : 1 ≤ K) :
    Guard.Bound (χ:=χ) (fun S => ∀ i ∈ S.M, Shape K S i) (Rate .height 2) := by
  obtain ⟨V,pv⟩ := Current.motion_for .height χ
  obtain ⟨P,pz⟩ := Current.angles_for .height χ
  have k := one_pos.trans_le pk
  refine (Breadths.count pv pz (show 0 < 1/K by positivity)).split
    (SoftTests.count pk) ?_
  intro S u
  let f := fun i => decide (S.d i ≤ K * Visits.width S i i)
  refine ⟨f,?_⟩
  intro i _
  by_cases e : f i = true
  · left
    intro j m
    obtain ⟨l,r⟩ := mem_fiber.mp m
    have d : S.d j ≤ K * Visits.width S j j := of_decide_eq_true (r.trans e)
    have v := Visits.measured (S:=S) (T:=j) j (card_pos.mp (by rw [S.s.size j l]; omega))
    obtain ⟨x,a,y,b,w⟩ := v.1
    refine ⟨x,a,y,b,le_trans ?_ w⟩
    change 1/K * S.d j ≤ _
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ k).mpr (d.trans_eq (mul_comm ..))
  right
  intro j m
  obtain ⟨l,r⟩ := mem_fiber.mp m
  exact (u _ l).resolve_left (fun d => e (r.symm.trans (decide_eq_true d)))

end
end Voronoi.Special
