import Voronoi.GraphCopies.Class

/-!
# Paying once for the class at each end
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

theorem classes (p : Bounded V l E L)
    (test : ∀ H ⊆ E, Simple V l H → ThinAt V H J) :
    ThinAt V E ((L+1)^2 * J) := by
  let c (x : Z) := (code p false x,code p true x)
  let W := (univ : Finset (Fin (L+1) × Fin (L+1)))
  have size : W.card = (L+1)^2 := by simp [W,pow_two]
  rw [← size]
  apply Log.Cut.Overlap.Thin.cover (L:=W) (fun u => E.filter (fun x => c x = u))
    (fun _ _ => filter_subset _ _) (fun x m => ⟨_,mem_univ _,mem_filter.mpr ⟨m,rfl⟩⟩)
  intro w _
  refine test _ (filter_subset _ _) ?_
  intro a e m x n t eq
  have q := (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm
  apply code_inj p (mem_filter.mp m).1 (mem_filter.mp n).1 t eq
  cases a
  · exact congrArg Prod.fst q
  exact congrArg Prod.snd q

end
end Voronoi.GraphCopies
