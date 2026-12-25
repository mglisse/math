import Voronoi.NamedRings.Selected

/-!
# Separate height estimates for the actual sites and the auxiliary names
-/

namespace Voronoi.NamedRings

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder Compression Mount LocalKeys LocalMount
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}
variable {κ : Type} {π₀ : κ → S.label} {name : S.label → S.label → κ}
variable {f : Finset S.label → Finset κ}
variable [LinearOrder κ] [Fintype κ]

theorem combined (s : 1 ≤ K) (l : 0 < b) (u : S.n ≤ 2^h) (v : Fintype.card (Time S) ≤ 2^h)
    (names : Copies.Names S.M π₀ name f) (card : Fintype.card κ ≤ 2^h)
    (test : Bands d h L b D K) (p : Mount.Base S U)
    (outer : NamedKeys.Check name S.M p.key h L m J K) :
    LocalRings.Geometric (p.place ∘ π₀) (events S π₀ f) L (b+m) (D+J) (16*K) := by
  refine NamedRings.geometric s names ?_
  intro Z β _ V A cap sync g
  have size : PlaneCopies.Sized S Z h := ⟨u,v,PlaneCopies.enough_of_card card v cap⟩
  refine ShortCore.split (fun e => ∀ i, A.rad p e (LocalKeys.first b m i) false < p.R) ?_ ?_
  · intro F d small
    exact ((g.sub d).pick (LocalKeys.first b m)).inside s l size small test
  intro F d large
  exact outer size.bound (sync.sub d) (((g.sub d).pick (LocalKeys.last b m)).outside s
    (fun e y j => g.terminal s (d y) (large e y) j))

end
end Voronoi.NamedRings
