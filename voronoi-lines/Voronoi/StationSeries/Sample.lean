import Voronoi.StationSeries.Ordered

/-!
# One spare row after a walk changes the scale
-/

namespace Voronoi.StationSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {w : Finset S.label → ℝ} {a₁ : Bool}

namespace Fixed
variable (p : Fixed T V E L P₀ Y c ε η R H τ)
include p

theorem scale (u : Walk V E e 4 z) (gap : 5 < j.val)
    (start : ∀ i, H*‖P-Y e‖ ≤ P₀.size (T.X i e)) :
    H*dist P (Y z) ≤ P₀.diam (T.X j z) := by
  let r : Fin n := ⟨0,by omega⟩
  let l : Fin n := ⟨5,by omega⟩
  have v : H*dist P (Y e) ≤ P₀.size (T.X r e) := by
    rw [dist_eq_norm]
    exact start r
  have h := (along p.toSeries p.highH u (i:=r) (j:=l) (by change 0+4 < 5; decide) v).2
  have t := p.jump (Walk.start (V:=V) u.last) (i:=l) (j:=j) gap
  have x := (p.outer _ u.last l).mem
  linarith only [h,t,p.plan.fit _ x,p.plan.last _ x,p.plan.pt x]

theorem base (u : Walk V E e 4 z) (gap : 5 < j.val) (o : Bool) :
    H*dist (T.Q e o) (Y z) ≤ P₀.diam (T.X j z) := by
  apply p.scale u gap
  intro i
  cases o
  · exact p.start _ u.root i _ (p.core _ u.root).left
  exact p.start _ u.root i _ (p.core _ u.root).right

end Fixed

end
end Voronoi.StationSeries
