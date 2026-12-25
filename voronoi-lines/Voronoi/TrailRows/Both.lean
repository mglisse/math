import Voronoi.TrailRows.Guard

/-!
# A point near both contacts of each pair
-/

namespace Voronoi.TrailRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {p q₀ D₁ r₁ : Finset S.label → ℝ} {g : Frame R3} {P₀ : Stations.Data S.label}
variable {guard₀ : Finset S.label → S.label → S.label → Prop} {o₀ : S.label → S.label → Bool}

namespace Marked

variable (v : Marked T V E L D₁ guard₀ Y H)
include v

theorem length (m₀ : e ∈ E) (i) :
    ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2 ≤ assigned T (Tilted.scale S) i e := by
  have a := v.outer e m₀ i
  unfold assigned Tilted.scale
  split
  · exact le_rfl
  exact Aspect.span a.mem a.left a.right

theorem positive (m₀ : e ∈ E) (i) : 0 < assigned T (Tilted.scale S) i e :=
  (ShortPairs.length_pos (v.outer _ m₀ i)).trans_le (v.length m₀ i)

theorem one (m₀ : e ∈ E) (i) :
    ∃ a, TwoScales.Small S (Y e) (assigned T (Tilted.scale S) i e)
      (T.X i e) (TwoScales.head a (T.l e).1 (T.l e).2) := by
  obtain ⟨a,r⟩ := v.stays e m₀ i
  have h : 100*dist (contact T i e a) (Y e) ≤ assigned T (Tilted.scale S) i e := by
    rw [dist_eq_norm]
    exact (mul_le_mul_of_nonneg_right (by linarith only [v.high] : 100 ≤ H) (norm_nonneg _)).trans (r i)
  exact ⟨!a,by cases a <;> exact h⟩

theorem both (m₀ : e ∈ E) (i) :
    ∀ z, z = (T.l e).1 ∨ z = (T.l e).2 →
      dist (S.Q (T.X i e) z) (Y e) ≤ 2*assigned T (Tilted.scale S) i e := by
  obtain ⟨a,r⟩ := v.one m₀ i
  have b : 100*dist (contact T i e false) (Y e) ≤ assigned T (Tilted.scale S) i e ∨
      100*dist (contact T i e true) (Y e) ≤ assigned T (Tilted.scale S) i e :=
    by cases a; exact .inr r; exact .inl r
  have h : dist (contact T i e true) (contact T i e false) ≤ assigned T (Tilted.scale S) i e :=
    (dist_eq_norm ..).trans_le (v.length m₀ i)
  have f := dist_triangle (contact T i e true) (contact T i e false) (Y e)
  have g := dist_triangle (contact T i e false) (contact T i e true) (Y e)
  rw [dist_comm (contact T i e false) (contact T i e true)] at g
  have u := v.positive m₀ i
  rintro _ (rfl | rfl)
  · change dist (contact T i e false) (Y e) ≤ _
    rcases b with b|b <;> linarith only [h,b,u,g]
  change dist (contact T i e true) (Y e) ≤ _
  rcases b with b|b <;> linarith only [h,b,u,f]

end Marked

end
end Voronoi.TrailRows
