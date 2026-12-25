import Voronoi.TopWalk.Gap

/-!
# The row just before a selected observation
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

theorem beyond (u : Walk V E e 4 z) (gap : 5 < j.val)
    (near : ∀ i, H*dist P (Y e) ≤ assigned T w i e) :
    1000*dist P (Y z) < StationBands.len T j z := by
  let l : Fin n := ⟨j.val-1,by omega⟩
  have a : 4 < l.val := by dsimp [l]; omega
  have b : l < j := by simp only [Fin.lt_def,l]; omega
  have g : 1000 ≤ H := by linarith only [p.big]
  have x := (mul_le_mul_of_nonneg_right g dist_nonneg).trans (p.scale u a near)
  linarith only [x,p.length u.last a b,S.positive_d _ (p.outer _ u.last l).mem]

theorem spread (u : Walk V E e 4 z) (gap : i.val+5+1 < j.val) :
    100*StationBands.len T i e < StationBands.len T j z := by
  let l : Fin n := ⟨j.val-1,by omega⟩
  have a : i.val+5 < l.val := by dsimp [l]; omega
  have b : l < j := by simp only [Fin.lt_def,l]; omega
  linarith only [p.jump u a,p.short u.root i,p.length u.last (by omega : 4 < l.val) b,
    S.positive_d _ (p.outer _ u.last l).mem]

end Fixed

end
end Voronoi.TopWalk
