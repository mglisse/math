import Voronoi.AspectRows.Thin

/-!
# A single bound independent of the aspect ratio
-/

namespace Voronoi.AspectRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Aspect
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

theorem exposed (d : ℕ) (p : 0 < τ) :
    Guard.Bound (χ:=some d) (fun S => ∃ a : ℝ, 0 < a ∧ Band S τ a) (Rate .height 1) := by
  obtain ⟨u,v,z⟩ := CourseCount.choose d
  let c := min u (τ/128000000)
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨ε,η,R,cfg,h⟩ := z pc (show c ≤ u from min_le_left ..)
  have g : 128000000*c ≤ τ := by linarith only [show c ≤ τ/128000000 from min_le_right ..]
  obtain ⟨x,b,t⟩ := thin (pointed cfg h g)
  obtain ⟨y,e,f⟩ := BroadRows.samples (some d) (by positivity : 0 < τ*(c/64))
  refine ⟨_,b.add e,?_⟩
  rintro S ⟨a,m,w⟩
  apply Guard.Pays.either (f:=x) (g:=y) t f
  rcases le_total (64*a) c with l|l
  · exact .inl ⟨a,m,l,w⟩
  right
  intro i r
  obtain ⟨x,k,y,j,o⟩ := (w _ r).1
  refine ⟨x,k,y,j,le_trans ?_ o⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [l]) p.le) (S.positive_d _ r).le

end
end Voronoi.AspectRows
