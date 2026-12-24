import Voronoi.Transverse.Plan

/-!
# Large contact diameters without any assumption on directions
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

/-- No common origin is supplied here. -/
def Wide (H : ℝ) (S : Sample R3 χ) := ∀ i ∈ S.M, S.r i ≤ H*S.d i

theorem wide_count_cost {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ) (P : Angles χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) (H : ℝ) : Feasible (χ:=χ) 0 (fun _ => Wide H) Λ := by
  refine count_with_cost V P pv pz (U:=Wide H) ?_ ?_
  · intro S p O F m i hi
    change S.r i/1 ≤ H*(S.d i/1)
    rw [div_one,div_one]
    exact p _ (m hi)
  have t : Repeated (χ:=χ) (LargeDiameter.Close H) Λ := by
    refine ⟨80400,2*V.need,_,pv,?_⟩
    intro q S h D
    exact D.advancing_with (V.test q) le_rfl (c:=1/4) (C:=201)
      (by norm_num) (by norm_num) (by norm_num) h.1.1
      (fun i hi j hj gap => LargeDiameter.advance h i hi j hj (by
        linarith only [gap,S.positive_d i hi]))
  obtain ⟨m,u,i⟩ := Exponent.mesh R3 (H+201) (by norm_num : (0:ℝ) < 1/16)
  refine t.partition m ?_
  intro S s
  have g : LargeDiameter H S := s
  refine ⟨Fin m,u ∘ LargeDiameter.view S,(card_le_univ _).trans (by simp),?_⟩
  intro j _
  let f := u ∘ LargeDiameter.view S
  have sub : (S.piece f j).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨g.sub sub,fun a h b l => i _ _ (g.bounded a (sub h)) (g.bounded b (sub l)) ?_⟩
  exact (mem_fiber.mp h).2.trans (mem_fiber.mp l).2.symm

theorem wide_count (V : Motion χ) (P : Angles χ) (H : ℝ) : Feasible (χ:=χ) 0 (fun _ => Wide H) := 
  wide_count_cost V P (V.slow _) P.slow H

end
end Voronoi.Guard
