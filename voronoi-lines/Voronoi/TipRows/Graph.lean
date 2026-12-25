import Voronoi.TipRows.Tags

/-!
# Density for a common code on spaced observations
-/

namespace Voronoi.TipRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows TipView
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {s : Fin m ↪o Fin n}

theorem graph (test : MixedBlocks.Test d (2*K+403) (1/(2*K)) (μ/2) δ ξ B b)
    (p : PinnedRows.Fan T V E L Y K G) (h : Enough K G δ ξ B) (sub : F ⊆ E)
    (s : LocalLists.Spaced t i l) (big : ∀ e ∈ E, ∀ j, ¬Small T Y e j μ)
    (u : LocalTilt.Net k (ξ/4)) (c : Code k) (v : ∀ e ∈ F, ∀ j, tag u T l (t j) e = c) :
    ThinAt V F ((L+1)^2 * (16*2)) := by
  let j : Fin b := ⟨0,test.steps⟩
  have a := lines u test.pos c (fun e m => v e m j)
  refine MixedLists.sparse test a (p.toSeen.sub sub) ?_
  intro W q w
  refine agree (U:=u.axis c.2) test p h (q.trans sub) w s
    (fun _ m j => big _ (sub (q m)) (t j)) ?_
  intro e m j
  have r := s.finish j
  exact near u p (sub (q m)) (by omega : t j < l) c (v e (q m) j)

end
end Voronoi.TipRows
