import Voronoi.TopWalk.Fixed
import Voronoi.StationSeries.Walk

/-!
# Propagating the assigned length between edges
-/

namespace Voronoi.TopWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

namespace Fixed
variable (p : Fixed T V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ)
include p

theorem scale (u : Walk V E e 4 z) (gap : 4 < j.val)
    (near : ∀ i, H*dist P (Y e) ≤ assigned T w i e) :
    H*dist P (Y z) ≤ S.d (T.X j z) := by
  let r : Fin n := ⟨0,by omega⟩
  have g : 2 ≤ H := by linarith only [p.big]
  exact (StationSeries.carry p.close p.later g u (i:=r) (j:=j) (by exact gap)
    (near r)).2.trans (p.low u.last j)

theorem jump (u : Walk V E e 4 z) (gap : i.val+5 < j.val) :
    S.d (T.X i e) ≤ S.d (T.X j z) := by
  let l : Fin n := ⟨i.val+1,by omega⟩
  have t := p.across false _ u.root _ u.root rfl i l (Nat.lt_succ_self _)
  have g : 2 ≤ H := by linarith only [p.big]
  have s : H*dist (Y e) (Y e) ≤ assigned T w l e := by
    rw [dist_self,mul_zero]
    exact p.nonneg u.root _
  have x := (StationSeries.carry p.close p.later g u (i:=l) (j:=j) (by exact gap) s).1
  have m := (p.outer _ u.root i).mem
  linarith only [p.ready.limits.high m,p.high u.root i,S.positive_d _ m,t,x,p.low u.last j]

end Fixed

end
end Voronoi.TopWalk
