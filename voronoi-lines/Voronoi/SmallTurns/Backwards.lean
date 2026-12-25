import Voronoi.SmallTurns.Pivot

/-!
# Discarding three rows and reversing the rest
-/

namespace Voronoi.SmallTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

theorem backwards (p : Fan T V E L Y K G) (h : Sizes K G μ A c)
    (q : ∀ e ∈ E, ∀ i, Small T Y e i μ) (length : b+3 ≤ n) :
    ∃ Q : Table S Z b, AngularRows.Pivot Q V E L A c := by
  let f (i : Fin b) : Fin n := ⟨i.rev.val+1,by omega⟩
  let j : Fin n := ⟨b+1,by omega⟩
  let l : Fin n := ⟨b+2,by omega⟩
  let k : Fin n := ⟨0,by omega⟩
  refine ⟨traced T l f,pivot (j:=j) (l':=k) p h ?_ ?_ ?_ (Nat.lt_succ_self _)
    (fun _ m i => q _ m (f i))⟩
  · intro i i' lt
    change i'.rev.val+1 < i.rev.val+1
    simp only [Fin.val_rev]
    omega
  · intro i
    exact Nat.succ_pos _
  intro i
  exact Nat.succ_lt_succ i.rev.isLt

end
end Voronoi.SmallTurns
