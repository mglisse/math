import Voronoi.TrailRows.Pass

/-!
# Comparing upper scales along one pair and then across a shared line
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

/-- Only observations of the very same pair enter this requirement. -/
def Returns (S : Sample R3 (some d)) (D₁ : Finset S.label → ℝ)
    (A : Finset S.label → S.label → S.label → Prop) (q₀ : Finset S.label → ℝ) (m : ℕ) :=
  ∀ {Z β : Type} {n L : ℕ} {V : Bool → Z → β} {E : Finset Z} {T : Table S Z n}
    {Y : Z → R3} {H : ℝ}, Marked T V E L D₁ A Y H →
    ∀ ⦃e⦄, e ∈ E → ∀ ⦃i j : Fin n⦄, i.val+m < j.val → Tilted.start q₀ (T.X i e) ≤ assigned T (Tilted.scale S) j e

namespace Marked

variable (v : Marked T V E L D₁ guard₀ Y H)
include v

theorem relay (r : Returns S D₁ guard₀ q₀ m) (m₀ : e ∈ E) (m₁ : z ∈ E)
    (h : V a e = V a z) (lt : i.val+m+1 < j.val) :
    Tilted.start q₀ (T.X i e) ≤ assigned T (Tilted.scale S) j z := by
  let l : Fin n := ⟨i.val+m+1,lt_trans lt j.isLt⟩
  have g : i.val+m < l.val := Nat.lt_succ_self _
  have f : l < j := lt
  exact (r v m₀ g).trans ((le_mul_of_one_le_left (v.positive m₀ l).le
    (by linarith only [v.high] : 1 ≤ H)).trans (v.later a e m₀ z m₁ h l j f))

theorem skip (r : Returns S D₁ guard₀ q₀ m)
    (gap : ∀ ⦃i j⦄, i < j → (t i).val+m+1 < (t j).val) :
    Tight (T.pick t) V E L (Tilted.start q₀) (Tilted.scale S) Y H := by
  have f := TopPins.restrict v.toTight (Subset.refl E) t
  exact ⟨f.toPinned,f.other,fun _ _ m _ u eq i j lt =>
    v.relay r (i:=t i) (j:=t j) m u eq (gap lt)⟩

end Marked

end
end Voronoi.TrailRows
