import Voronoi.Tickets.Test

/-!
# Moving requests backwards in time
-/

namespace Voronoi.Inset

open Finset Tickets
open scoped Classical
noncomputable section

variable {ι α κ τ : Type} [LinearOrder τ]
variable {I : Finset ι} {e : ι → α × α} {k : ι → κ} {p q : ι → τ}
variable {i j : ι} {b n D : ℕ}


/-- The later time is still before the next request of the same name.
Only the later times need to have disjoint name spans. -/
structure Between (I : Finset ι) (p q : ι → τ) (e : ι → α × α) (k : ι → κ) : Prop where
  low : ∀ i ∈ I, p i ≤ q i
  high : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → k i = k j → p i < p j → q i ≤ p j

def even (t : Fin b) : Fin (2*b) := ⟨2*t.val,by omega⟩
def odd (t : Fin b) : Fin (2*b) := ⟨2*t.val+1,by omega⟩

theorem order (t : Fin b) : even t < odd t := Nat.lt_succ_self _

theorem skip {t u : Fin b} (h : t < u) : odd t < even u :=
  Fin.lt_def.mpr (by unfold even odd; dsimp; omega)

end
end Voronoi.Inset
