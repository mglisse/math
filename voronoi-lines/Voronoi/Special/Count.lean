import Voronoi.Special.Shapes
import Voronoi.Span.Travel

/-!
# Mixing a common scale with independent tests on individual marks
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

def Eligible (K : ℝ) (S : Sample R3 χ) :=
  ∃ R : ℝ, 0 < R ∧ ∀ i ∈ S.M,
    (S.d i ≤ K * R ∧ R * Visits.width S i i ≤ S.d i ^ 2) ∨ Shape K S i

theorem count (pk : 1 ≤ K) :
    Guard.Bound (χ:=χ) (Eligible K) (Rate .height 2) := by
  refine (Span.between_count pk).split (shapes pk) ?_
  rintro S ⟨R,p,u⟩
  let f := fun i => decide (S.d i ≤ K * R ∧ R * Visits.width S i i ≤ S.d i ^ 2)
  refine ⟨f,?_⟩
  intro i _
  by_cases e : f i = true
  · left
    refine ⟨S.d,fun j => Visits.width S j j,?_,R,p,?_⟩
    · intro j m
      have l := (mem_fiber.mp m).1
      exact ⟨rfl, Visits.measured (S:=S) j (card_pos.mp (by rw [S.s.size j l]; omega))⟩
    intro j m
    exact of_decide_eq_true ((mem_fiber.mp m).2.trans e)
  right
  intro j m
  obtain ⟨l,r⟩ := mem_fiber.mp m
  exact (u _ l).resolve_left (fun d => e (r.symm.trans (decide_eq_true d)))

end
end Voronoi.Special
