import Voronoi.PressureJump.Near

/-!
# One intervening observation gives a pressure gap on adjacent pairs
-/

namespace Voronoi.PressureJump

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows SpatialTree
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀}
variable {F₀ : Finset ↥S.M} {p q₀ : Finset S.label → ℝ}
variable {x₀ y₀ z₀ : ↥S.M → S.label} {u₀ : ↥S.M → Node f}
variable {r₀ : ↥S.M → ℤ} {b₀ : ↥S.M → ℕ} {g : Frame R3} {o' : Bool}
variable {P₀ : Stations.Data S.label} {w : Finset S.label → S.label → S.label → ℝ}

namespace Fixed
variable (d₀ : Markers.Column S p q₀ F₀ k b₀ r₀ x₀ y₀ z₀ u₀ g o o')
variable (v : Fixed T V E L p q₀ F₀ x₀ y₀ Y H)
include v
include d₀

theorem jump (m₀ : e ∈ E) (lt : i < j) :
    Tilted.start q₀ (T.X i e) ≤ assigned T (Tilted.scale S) j e := by
  obtain ⟨a,r⟩ := v.close_end m₀ j
  have gap := v.later false e m₀ e m₀ rfl i j lt
  rw [v.size e m₀ i,v.size e m₀ j] at gap
  rw [v.size e m₀ j]
  have pos := (ShortPairs.length_pos (v.outer _ m₀ i)).le
  exact Annular.pressure d₀ v.measured (v.use _ m₀ i) (v.use _ m₀ j)
    ((mul_le_mul_of_nonneg_right v.high pos).trans gap)
    (v.near_both m₀ i) (v.near_both m₀ j) r

theorem relay (m₀ : e ∈ E) (m₁ : z ∈ E) (h : V a e = V a z) (lt : i.val+1 < j.val) :
    Tilted.start q₀ (T.X i e) ≤ assigned T (Tilted.scale S) j z := by
  let l : Fin n := ⟨i.val+1,lt_trans lt j.isLt⟩
  have g : i < l := Nat.lt_succ_self _
  have f : l < j := lt
  have pos := (ShortPairs.length_pos (v.outer _ m₀ l)).le.trans_eq (v.size e m₀ l).symm
  exact (v.jump d₀ m₀ g).trans ((le_mul_of_one_le_left pos
    (by linarith only [v.high] : 1 ≤ H)).trans (v.later a e m₀ z m₁ h l j f))

end Fixed

end
end Voronoi.PressureJump
