import Voronoi.LocalTrials.Choose

/-!
# The union of all patches using one specified edge
-/

namespace Voronoi.HingeRows

open Finset Endpoint Timeline LocalForks
open scoped Classical
noncomputable section

variable {ι α β γ δ : Type} {E V : Finset (δ × δ)} {A B C D : δ × δ}
variable {h n m r L : ℕ} {u : ι → ℕ} {o : Suffix.Role} {f : Suffix.Board ι α β γ}
variable {name : δ × δ → β} {v : δ → α} {q : δ → ι} {x : Fin h → δ × δ → ι}


def around (E : Finset (δ × δ)) (A : δ × δ) :=
  E.filter fun B => ∃ V ⊆ E, Patch V ∧ A ∈ V ∧ B ∈ V

theorem sub (E : Finset (δ × δ)) (A : δ × δ) : around E A ⊆ E := filter_subset _ _

theorem inside (p : Patch V) (w : V ⊆ E) (a : A ∈ V) : V ⊆ around E A :=
  fun _ b => mem_filter.mpr ⟨w b,V,w,p,a,b⟩

theorem present (a : A ∈ E) : (around E A).Nonempty :=
  ⟨A,inside (Patch.pair (self _)) (by simp [a]) (by simp : A ∈ ({A,A} : Finset _))
    (by simp)⟩

def takeEven (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩

def rounds (l : 3*(2*n) ≤ h) := LocalTrials.pick l ∘ takeEven

end
end Voronoi.HingeRows
