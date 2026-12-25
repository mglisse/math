import Voronoi.JointRows.Trial

/-!
# Local annuli yield simultaneous tests on all stars
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open LocalGrid GraphCopies StarTriples
variable {Z δ : Type} {V : Bool → Z → δ} {e : Z → Name γ ι}
variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)} {A : γ × γ → Finset ι} {p : γ → ι → ℝ}

variable [Fintype ι] [Nonempty ι] {R : Z → Annuli (b+1) 100}

theorem probes (m : Matches u p A) (o : LocalRings.Ordered V R)
    (w : ∀ z, Witnessed p A (R z) (e z)) :
    ∃ x : Fin b → Z → ι, (∀ k z, x k z ∈ A (labels (e z))) ∧
      (∀ k l, k < l → ∀ z y a, V a z = V a y → u (x k z) < u (x l y)) ∧
      ∀ k z a, lengthAt p (e z) (x k z) a ≤ 10 * step ι (u (x k z)) := by
  choose x mem win near using fun k z => annuli m (w z) k
  refine ⟨x,mem,?_,near⟩
  intro k l lt z y a eq
  have g := o.gaps a y z eq.symm _ _ (Fin.succ_lt_succ_iff.mpr (Fin.rev_lt_rev.mpr lt))
  by_contra! h
  linarith only [g,(win k z).1,(win l y).2,(R y).lo_pos l.rev.succ,(R y).valid l.rev.succ,
    smaller ι h]

end
end Voronoi.JointRows
