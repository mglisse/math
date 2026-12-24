import Voronoi.Span.Diameter

/-!
# A bounded diameter ratio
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
open Breadth Travel Transverse ContactOrder

theorem wide_count (v : Current.Profile μ V) (z : Rate μ 0 P.labels) (h : 0 < R) :
    Guard.Bound (χ:=χ) (wide R) (Rate μ 2) := by
  refine Guard.Bound.from_feasible ((diameter v z).bands R 2 (Rate.const 1) ?_)
  rintro q S ⟨D,u⟩
  refine ⟨S.d,S.positive_d,?_,fun I sub b => represents b⟩
  intro A
  obtain ⟨i,m⟩ := A.full 0
  obtain ⟨j,l⟩ := A.full 1
  have b := A.gaps (by decide : (0 : Fin 2) < 1) i m j l
  exact False.elim (b.not_ge ((u _ (A.sub _ l)).2.trans
    (mul_le_mul_of_nonneg_left (u _ (A.sub _ m)).1 h.le)))

end
end Voronoi.Span
