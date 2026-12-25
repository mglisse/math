import Voronoi.WideRows.Radius
import Voronoi.DiameterBand.Count

/-!
# Large diameters with arbitrary radii
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

theorem separated (d : ℕ) (pc : 1 ≤ C) :
    Guard.Bound (χ:=some d) (fun S => Guard.Wide C S ∧ Breadth.BandGap (8*C) S)
      (Rate .height 1) := by
  obtain ⟨L,h⟩ := LocalMount.price d (R3 × ℝ)
  obtain ⟨K,k₀,x,y,u,v,test⟩ := position_of (C:=C) d L
  obtain ⟨f,r,c⟩ := h k₀ u v
  refine ⟨f,r,?_⟩
  rintro S ⟨w,z⟩
  obtain ⟨p,key,t⟩ := test (Budget.levels S.n) S w
  exact c S ⟨p,t,fun _ m _ l e => band key pc w z m l e⟩

theorem samples (χ : Option ℕ) (C : ℝ) :
    Guard.Bound (χ:=χ) (Guard.Wide C) (Rate .height 1) := by
  have pm : 1 ≤ max 1 C := le_max_left ..
  have pay (d : ℕ) : Guard.Bound (χ:=some d) (Guard.Wide C) (Rate .height 1) := by
    refine separate (8*max 1 C) (separated d pm) ?_
    intro S p M sub g
    exact ⟨fun _ l => (p _ (sub l)).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (S.positive_d _ (sub l)).le),g⟩
  cases χ with
  | none =>
    obtain ⟨f,v,c⟩ := pay 0
    exact ⟨f,v,fun S h => c (ContactOrder.recorded S) h⟩
  | some d => exact pay d

end
end Voronoi.WideRows
