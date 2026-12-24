import Voronoi.AxisTests.Far

/-!
# Partitioning directions and choosing a distant contact
-/

namespace Voronoi.AxisTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Trials
variable {τ : ℝ}

theorem patch (pC : 0 < C) (pc : 0 < c) (pk : 0 < τ)
    (next : Plain μ (χ:=χ) (OffAxis.Prepared C H c τ)) : Plain μ (χ:=χ) (OffAxis C H c) := by
  obtain ⟨m,code,step⟩ := Exponent.mesh R3 1 (by positivity : 0 < τ/(8*C))
  refine next.partition (m*2) ?_
  rintro S ⟨sm,N,z,a⟩
  let P (i) := ∃ x ∈ i, S.d i/2 ≤ ‖S.Q i x‖ ∧ inner ℝ (S.T N i) (S.Q i x) ≤ τ*S.d i
  let f := fun i => (code (S.T N i),decide (P i))
  refine ⟨_,f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (hj : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp hj).2
  refine ⟨sm.sub sub,N,decide (P i),z.sub sub,a.sub sub,?_,?_⟩
  · intro l hl j hj
    exact (step _ _ (a.unit pc (sub hj)).le (a.unit pc (sub hl)).le
      (congrArg Prod.fst ((eq _ hj).trans (eq _ hl).symm))).le
  · intro j hj
    have e : decide (P j) = decide (P i) := congrArg Prod.snd (eq _ hj)
    rw [← e]
    by_cases h : P j
    · obtain ⟨x,hx,r,v⟩ := h
      exact ⟨x,hx,r,(decide_eq_true v).trans (decide_eq_true ⟨x,hx,r,v⟩).symm⟩
    · obtain ⟨x,hx,r⟩ := Sample.far (sub hj)
      exact ⟨x,hx,r,(decide_eq_false (fun w => h ⟨x,hx,r,w⟩)).trans (decide_eq_false h).symm⟩

end
end Voronoi.AxisTests
