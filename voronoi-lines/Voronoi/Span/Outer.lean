import Voronoi.Span.Fixed

/-!
# Returning to a common position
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

theorem terminals (v : Current.Profile μ V) (z : Rate μ 0 P.labels) :
    Feasible (χ:=χ) 0 (fun _ S => normalized S ∧ Positions.Ready S) (Rate μ 2) := by
  refine spatial R3 (fixed P z) (by norm_num : (0:ℝ) < 1000)
    v.need (v.cap (fun h => (V h).need)) ?_
  rintro q S eq ⟨b,x,g,spread,G⟩
  refine ⟨x ∘ g,?_,?_⟩
  · intro i hi a
    subst q
    exact Positions.early_with ((V (levels S.n)).test (levels S.n)) (by norm_num) spread G hi a
  · intro i _
    apply Sample.represents_inUnits _ (x (g i)) one_pos
    refine ⟨?_,Positions.at_origin spread G i⟩
    intro j hj
    change S.d j/1 ∈ _
    rw [div_one]
    exact b _ ((S.inside (f:=x ∘ g) (i:=i) (j:=j)).mp hj).1

end
end Voronoi.Span
