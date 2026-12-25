import Voronoi.LocalMount.Project

/-!
# The one-band test below the common position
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

namespace Ordered
variable (r : Ordered p A V E L K)
include r

theorem compared (m : e ∈ E) (y : z ∈ E) (d : V a e = V a z)
    (u : A.group p e = k) (v : A.group p z = k) :
    dist (A.place p e a (A.C e)) (A.place p z a (A.C z)) =
    dist ((A.onBand p k).data e a) ((A.onBand p k).data z a) := by
  have g : p.plan.idx (A.C e) = p.plan.idx (A.C z) := u.trans v.symm
  have l : site (A.f e) a = site (A.f z) a := by
    have d := r.copies.fixed a m y d
    cases a <;> exact d
  have x : visits (A.f e) (mark S (A.C e)) := visited (r.core _ m)
  have w : visits (A.f z) (mark S (A.C z)) := visited (r.core _ y)
  unfold Sheet.place CoreTable.Table.data
  rw [A.label,A.label,←l,p.localize _ g,p.plan.close _ _ g,
    p.plan.correct (x.inc a) u,p.plan.correct (l.symm ▸ w.inc a) v]
  rfl

theorem valid (s : 1 ≤ K) (small : ∀ e ∈ E, ∀ i, A.rad p e i false < p.R)
    (same : ∀ e ∈ E, A.group p e = k) :
    CoreTable.Valid (A.onBand p k) V E L K := by
  have g (e) (m : e ∈ E) (i) : p.plan.idx (A.X i e) = k :=
    (p.equal (small e m i)).trans (same e m)
  have v (e) (m : e ∈ E) (i a) :=
    A.measured p (r.core _ m) (r.step _ m i) (same _ m) (g e m i) a
  have core (e) (m : e ∈ E) : visits (A.f e) (mark S (A.C e)) := visited (r.core _ m)
  have step (e) (m : e ∈ E) (i) : visits (A.f e) (mark S (A.X i e)) := visited (r.step _ m i)
  refine ⟨p.plan.single k,r.copies,s,
    fun _ m => p.plan.holds (core _ m) (same _ m),
    fun _ m i => p.plan.holds (step _ m i) (g _ m i),
    fun _ m i a => (r.pos _ m i a).trans_le (v _ m i a).1,?_,?_⟩
  · intro a e m z u d i o
    rw [←r.compared m u d (same _ m) (same _ u)]
    exact (r.close a _ m _ u d i o).trans (v _ m i o).1
  intro a e m z u d i j lt x y
  have low := mul_le_mul_of_nonneg_left (v e m i x).2 (zero_le_one.trans s)
  linarith only [low,r.later a e m z u d i j lt x y,(v z u j y).1]

end Ordered

end
end Voronoi.LocalMount
