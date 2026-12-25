import Voronoi.PinnedScale.Point

/-!
# Restoring the original contact diameters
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

theorem replace (p : Series T V E L w Y G)
    (u : ∀ e ∈ E, ∀ i, S.d (T.X i e) = w (T.X i e)) : Series T V E L S.d Y G := by
  refine ⟨p.toSeen,fun _ _ => le_rfl,?_,?_,?_,?_⟩
  · intro e m i r b
    rw [u _ m i]
    exact p.start _ m i _ b
  · intro e m i r b
    rw [u _ m i]
    exact p.near _ m i _ b
  · intro a e m z l eq i
    rw [u _ m i]
    exact p.close _ _ m _ l eq i
  intro a e m z l eq i j lt
  rw [u _ m i,u _ l j]
  exact p.later _ _ m _ l eq _ _ lt

namespace Tagged
variable (p : Tagged T V E L w Y G tag j₀ η K)
include p

theorem restored (h : Inside t l l') (gap : H ≤ G) :
    Series (T.pick t) V E L S.d Y H :=
  (replace (p.toSeries.restrict (Subset.refl _) t) (fun _ m => p.actual h m)).weaken gap

theorem anchor (h : Inside t l l') (gap : H ≤ G) (m : e ∈ E) (i j : Fin b) :
    H*‖contact (T.pick t) i e false-Y e‖ ≤ S.d ((T.pick t).X j e) := by
  rw [p.actual h m j]
  exact (mul_le_mul_of_nonneg_right gap (norm_nonneg _)).trans (p.small _ m _ _)

end Tagged

end
end Voronoi.PinnedScale
