import Voronoi.LocalMount.Transfer

/-!
# At each vertex the inner test uses only one band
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

def Bands (d h L n D : ℕ) (K : ℝ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} [Fintype Z]
    {V : Bool → Z → β} {E : Finset Z} {T : CoreTable.Table S Z n},
    PlaneCopies.Sized S Z h → CoreTable.Valid T V E L K → ThinAt V E D

theorem Ordered.inside [Fintype Z] (r : Ordered p A V E L K) (s : 1 ≤ K) (l : 0 < n)
    (u : PlaneCopies.Sized S Z h) (small : ∀ e ∈ E, ∀ i, A.rad p e i false < p.R)
    (test : Bands d h L n D K) :
    ThinAt V E D := by
  refine together (A.group p) ?_ ?_
  · intro a e m z y eq
    have low := (le_mul_of_one_le_left dist_nonneg s).trans
      (r.close a _ m _ y eq ⟨0,l⟩ false)
    exact (p.eq _ _).mp (Classical.byContradiction fun n =>
      (small _ m ⟨0,l⟩).not_ge (((p.far _ _ n).trans (le_max_left ..)).trans low))
  intro F g ne same
  obtain ⟨z,m⟩ := ne
  exact test (S:=p.plan.block (A.group p z)) u
    ((r.sub g).valid s (fun _ x => small _ (g x)) (fun _ y => same _ y _ m))

end
end Voronoi.LocalMount
