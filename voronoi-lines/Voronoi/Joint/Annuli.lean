import Voronoi.Joint.Times

/-!
# The unused innermost shell puts the core after the observations
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open Exponent.Count
variable {A : γ × γ → Finset ι} {p : γ → ι → ℝ}
variable {z : Tag γ ι × Tag γ ι} {e : γ × γ} {H : Finset (Tag γ ι × Tag γ ι)}
variable {R : Annuli (b+1) 100}

variable [Fintype ι] [Nonempty ι]

theorem annuli (m : Matches u p A) (w : Witnessed p A R z) (k : Fin b) :
    ∃ i ∈ A (labels z), Window R k.rev.succ (step ι (u i)) ∧
      ∀ a, lengthAt p z i a ≤ 10 * step ι (u i) := by
  obtain ⟨⟨j,jm,c⟩,s⟩ := w
  obtain ⟨i,im,d⟩ := s k.rev.succ
  obtain ⟨l,lm,g⟩ := s 0
  have x := locate m lm jm c g
  have y := locate m im jm c d
  have o := time_lt (Fin.succ_pos k.rev) x.1 y.1
  have a : u i < u j := by omega
  rw [min_eq_left a.le] at y
  exact ⟨i,im,y⟩

/-- All conclusions about times are uniform across the edges. -/
theorem probes (m : Matches u p A) (w : ∀ z ∈ H, Witnessed p A R z) :
    ∃ x : Fin b → Tag γ ι × Tag γ ι → ι,
      (∀ k, ∀ z ∈ H, x k z ∈ A (labels z)) ∧
      (∀ k l, k < l → ∀ e ∈ H, ∀ g ∈ H, u (x k e) < u (x l g)) ∧
      ∀ k, ∀ z ∈ H, ∀ a, lengthAt p z (x k z) a ≤ 10 * step ι (u (x k z)) := by
  choose! x mem win near using fun k z h => annuli m (w z h) k
  refine ⟨x,mem,?_,near⟩
  intro k l lt e he g hg
  exact time_lt (Fin.succ_lt_succ_iff.mpr (Fin.rev_lt_rev.mpr lt)) (win l g hg) (win k e he)

end
end Voronoi.Joint
