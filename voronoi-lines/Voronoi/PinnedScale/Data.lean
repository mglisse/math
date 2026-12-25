import Voronoi.PinnedScale.Diameter

/-!
# The spacing law for normals on interior rows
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

namespace Tagged
variable (p : Tagged T V E L w Y G tag j₀ η K)
include p

theorem ring (h : Inside t l l') :
    TurnDecay.Data V E (normalAt (T.pick t)) (slope (T.pick t)) K := by
  refine ⟨by linarith only [p.bigK],?_,?_,?_⟩
  · intro e m i
    have r := (p.outer _ m (t i)).mem
    exact div_pos (S.positive_d _ r) (S.positive_r _ r)
  · intro a e m z u eq i j lt
    exact (p.compare m u eq (h.start i) (t.strictMono lt)).2.1
  intro a e m z u eq i j lt
  exact (p.compare m u eq (h.start i) (t.strictMono lt)).2.2

end Tagged

end
end Voronoi.PinnedScale
