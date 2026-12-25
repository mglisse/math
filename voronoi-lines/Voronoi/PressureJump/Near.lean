import Voronoi.PressureJump.Fixed

/-!
# Both short contacts are within twice the chord length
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

theorem both {X Z O : R3} {v : ℝ} (s : dist Z X = v)
    (h : 100*dist X O ≤ v ∨ 100*dist Z O ≤ v) :
    dist X O ≤ 2*v ∧ dist Z O ≤ 2*v := by
  have a := (dist_nonneg : 0 ≤ dist Z X)
  have f := dist_triangle Z X O
  have g := dist_triangle X Z O
  rw [dist_comm X Z] at g
  rcases h with h | h <;> constructor <;> linarith only [s,h,a,f,g]

namespace Fixed
variable (d₀ : Markers.Column S p q₀ F₀ k b₀ r₀ x₀ y₀ z₀ u₀ g o o')
variable (v : Fixed T V E L p q₀ F₀ x₀ y₀ Y H)
include v

theorem close_end (m₀ : e ∈ E) (i) :
    ∃ a, TwoScales.Small S (Y e) (ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2)
      (T.X i e) (TwoScales.head a (T.l e).1 (T.l e).2) := by
  obtain ⟨a,r⟩ := v.stays e m₀ i
  have h : 100*dist (contact T i e a) (Y e) ≤
      ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2 := by
    rw [dist_eq_norm,← v.size e m₀ i]
    exact (mul_le_mul_of_nonneg_right (by linarith only [v.high] : 100 ≤ H) (norm_nonneg _)).trans (r i)
  exact ⟨!a,by cases a <;> exact h⟩

theorem near_both (m₀ : e ∈ E) (i) :
    ∀ z, z = (T.l e).1 ∨ z = (T.l e).2 →
      dist (S.Q (T.X i e) z) (Y e) ≤ 2*ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2 := by
  obtain ⟨a,r⟩ := v.close_end m₀ i
  have h := both (X:=contact T i e false) (Z:=contact T i e true) (O:=Y e)
    (v:=ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2) (dist_eq_norm ..)
    (by cases a; exact .inr r; exact .inl r)
  rintro _ (rfl | rfl)
  · exact h.1
  exact h.2

end Fixed

end
end Voronoi.PressureJump
