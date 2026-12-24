import Voronoi.Trials.Groups

/-!
# One spatial test in the joint position and width coordinates
-/

namespace Voronoi.Trials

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

theorem width (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (pv : Current.Profile μ V) (leaf : Feasible 0 (fun _ => T) (Rate μ 2))
    (len : Rate μ 0 x) (sf : Rate μ 2 f) (R : ℝ)
    (plan : ∀ q S, U S → ∃ a : R3 → E, ∃ w, Tasks S a w T q (x (levels S.n)) f R) :
    Feasible 0 (fun _ => U) (Rate μ 2) := by
  refine Width.spaced_in (E × ℝ) (groups E pv leaf len sf R) ?_
  intro q S d
  obtain ⟨T,w,t⟩ := plan q S d
  obtain ⟨u,h⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  refine ⟨_,_,_,spacing t.toGauge x,?_⟩
  intro c i _ g t₀
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨T,w,x,g,t.sub sub,t.toGauge.sub sub,t₀,fun j hj => ⟨_,(h j (sub hj)).1,rfl⟩⟩

end
end Voronoi.Trials
