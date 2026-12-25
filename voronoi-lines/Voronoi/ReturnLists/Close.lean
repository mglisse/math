import Voronoi.ReturnLists.Small

/-!
# Removing the marks without a return
-/

namespace Voronoi.ReturnLists

open Finset Fine Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable [PartialOrder γ] [LinearOrder τ]
variable [LinearOrder δ] {y : ι → τ} {H W : ι → δ}
variable [Fintype α] {v₀ : ι → γ}
open Revisits (Comes returning Given charge closeCount narrow smaller larger Finish Localized Free Times both)

/-- The maximal diameter fixes the given node on a short pair
once the band is known. The point below depends on that pair alone. -/
theorem close (z : Ready I a p q d s G f h K N)
    (u : Close I a p t r v₀ G f R k y H W h K N) :
    ∃ J ⊆ I, I.card ≤ K*charge N (closeCount N) + J.card ∧
      (∀ j ∈ J, Comes I R j ∧ ¬ G j) ∧ Given J a p t f (K*(closeCount N+1)) := by
  obtain ⟨J,j,b,bands,m⟩ := returning z u.here
    fun _ g => (u.sub g).free (z.sub g)
  refine ⟨J,j,b,m,fun c => ((z.sub j).long c).trans ?_,r,v₀,
    fun i x => u.rest i (j x) (m _ x).1 (m _ x).2,?_⟩
  · rw [mul_add,mul_one]; omega
  refine (reduce ?_).trans (bands.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  intro i x l w e k
  have a₀ := u.pair (j x) (j w) (Prod.ext e k)
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj a₀
  exact Prod.ext eq₁ (Prod.ext eq₂ k)

end
end Voronoi.ReturnLists
