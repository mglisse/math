import Voronoi.Span.Outer

/-!
# A fixed diameter interval anywhere in space
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry

open Width

theorem normalized_count (v : Current.Profile μ V) (z : Rate μ 0 P.labels) :
    Feasible (χ:=χ) 0 (fun _ => normalized) (Rate μ 2) := by
  refine spaced (Span.terminals v z) ?_
  intro _ S b
  obtain ⟨i,p⟩ := S.choose_role 0
  let x := fun j => S.Q j (i j)
  refine ⟨x,fun j => 100*S.d j,_,one_band x (by norm_num : (0:ℝ) < 100) ?_,?_⟩
  · intro j hj
    constructor <;> linarith only [(b j hj).1,(b j hj).2]
  · intro c u _ g G
    have sub : (S.piece c u).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    refine ⟨hereditary S _ sub b,x,g,?_,G⟩
    intro j hj y hy
    exact (S.s.mark j (sub hj)).spread _ hy _ (p j (sub hj)).1

theorem diameter (v : Current.Profile μ V) (z : Rate μ 0 P.labels) :
    Feasible (χ:=χ) 0 (fun _ S => OneBand S.M S.d) (Rate μ 2) := by
  refine (Span.normalized_count v z).normalize ?_
  rintro _ S ⟨D,p,b⟩
  exact S.represents_inUnits 0 p (fun _ h => normal_band p (b _ h))

end
end Voronoi.Span
