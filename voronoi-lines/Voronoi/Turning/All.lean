import Voronoi.Turning.Patch

/-!
# All marks with a turning pair
-/

namespace Voronoi.Turning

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
open Nearby Guard
variable {D : ℕ}

theorem all (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (a : 0 < A) :
    Bound (χ:=χ) (Nearby.Turning A) (Rate μ 2) := by
  obtain ⟨H,B,K,c,M,γ,ρ,p,_⟩ := tune (V 0) P a
  refine (Bound.from_feasible (AxisTests.wide pv pz H)).split (narrow_count p pv pz) ?_
  intro S w
  let f := fun i => decide (S.r i ≤ H*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl (fun _ m => of_decide_eq_true ((eq _ m).trans z))
  exact .inr ⟨w.sub sub,fun _ m => lt_of_not_ge (fun e => z
    ((eq _ m).symm.trans (decide_eq_true e)))⟩

end
end Voronoi.Turning
