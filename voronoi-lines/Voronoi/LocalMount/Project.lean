import Voronoi.LocalMount.Ordered

/-!
# Projecting to the normalized data in one band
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

def Sheet.group (A : Sheet S Z n) (p : Base S U) (e : Z) := p.plan.idx (A.C e)

def Sheet.onBand (A : Sheet S Z n) (p : Base S U) (k : ℕ) :
    CoreTable.Table (p.plan.block k) Z n :=
  ⟨A.l,mark S ∘ A.C,fun i => mark S ∘ A.X i⟩

theorem Sheet.label (A : Sheet S Z n) (p : Base S U) (k e a) :
    (A.onBand p k).label e a = site (A.f e) a := by cases a <;> rfl

theorem Sheet.nearby {u v : Time S} (p : Base S U) (A : Sheet S Z n) (e a)
    (hu : u ∈ pairs S (A.l e)) (hv : v ∈ pairs S (A.l e))
    (cu : p.plan.idx u = k) (cv : p.plan.idx v = k) :
    dist (A.place p e a u) (A.place p e a v) =
    dist (point (p.plan.block k) (site (A.f e) a) (mark S u))
      (point (p.plan.block k) (site (A.f e) a) (mark S v)) := by
  have g : p.plan.idx u = p.plan.idx v := cu.trans cv.symm
  have m : visits (A.f e) (mark S u) := visited hu
  have n : visits (A.f e) (mark S v) := visited hv
  rw [place,p.localize _ g,p.plan.close _ _ g,
    p.plan.correct (m.inc a) cu,p.plan.correct (n.inc a) cv]
  rfl

theorem Sheet.measured (A : Sheet S Z n) (p : Base S U)
    (base : A.C e ∈ pairs S (A.l e)) (step : A.X i e ∈ pairs S (A.l e))
    (eq : A.group p e = k) (next : p.plan.idx (A.X i e) = k) (a) :
    (A.onBand p k).t e i a ∈ Set.Icc (A.rad p e i a) (3*A.rad p e i a) := by
  have m : visits (A.f e) (mark S (A.C e)) := visited base
  have n : visits (A.f e) (mark S (A.X i e)) := visited step
  unfold CoreTable.Table.t CoreTable.Table.M Sheet.rad
  rw [A.label p k,A.nearby p e a step base next eq]
  exact ContactOrder.measured (S:=p.plan.block k) (p.plan.holds m eq).mem
    (p.plan.holds n next).mem (site (A.f e) a) (p.plan.single _)

end
end Voronoi.LocalMount
