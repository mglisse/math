import Voronoi.LocalMount.Outside

/-!
# One test with the sum of the lengths for arbitrary radii
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}

theorem Bands.gap (u : Bands d h L n D K) (s : 1 ≤ K) (l : K ≤ G) :
    Bands d h L n D G := fun w g => u w (g.weaken s l)

theorem combined (s : 1 ≤ K) (l : 0 < b) (u : S.n ≤ 2^h) (v : Fintype.card (Time S) ≤ 2^h)
    (test : Bands d h L b D K) (p : Mount.Base S U)
    (outer : LocalKeys.Test S.M p.key h L m J K) :
    LocalRings.Geometric p.place (pairs S) L (b+m) (D+J) (16*K) := by
  refine geometric s ?_
  intro Z β _ V A cap g
  have size : PlaneCopies.Sized S Z h := ⟨u,v,PlaneCopies.enough u v cap⟩
  refine ShortCore.split (fun e => ∀ i, A.rad p e (LocalKeys.first b m i) false < p.R) ?_ ?_
  · intro F d small
    exact ((g.sub d).pick (LocalKeys.first b m)).inside s l size small test
  intro F d large
  exact outer size.bound (((g.sub d).pick (LocalKeys.last b m)).outside s
    (fun e y j => g.terminal s (d y) (large e y) j))

end
end Voronoi.LocalMount
