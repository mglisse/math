import Voronoi.PinnedScale.Law

/-!
# Deriving the change from a transverse pair at each mark
-/

namespace Voronoi.PinnedScale

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

theorem of_loans (scale : TransverseCap.Scale C η) (g : TransverseCap.Modulus A C)
    (turn : Nearby.Turning A S) (common : Breadth.Common S 1) (high : 10^8 ≤ H)
    (bands : Breadth.BandGap H S) (z : Breadth.Loans S η (10*C) w tag) :
    Law S w tag η (factor C) := by
  intro I m r a I' l r' b eq near grow
  obtain ⟨u,t⟩ := TransverseCap.separated scale g high z bands m a l b (turn _ m)
    (common _ m _ a _ l _ b) eq near grow
  have pn := norm_nonneg (normal S I r-normal S I' r')
  have pr := S.positive_r _ m
  have pd := S.positive_d _ m
  have lo : (4000:ℝ) ≤ factor C := le_max_left ..
  have hi : 2*C ≤ factor C := le_max_right ..
  refine ⟨u,(div_le_iff₀ pr).mpr ?_,?_⟩
  · linarith only [t.low,u,mul_le_mul_of_nonneg_right lo (mul_nonneg pr.le pn)]
  rw [← mul_div_assoc,le_div_iff₀ pr]
  rw [u] at pd ⊢
  linarith only [t.high,mul_le_mul_of_nonneg_right hi pd.le]

end
end Voronoi.PinnedScale
