import Voronoi.Compression.Rates

/-!
# Graphs admitting the three comparisons on small sets
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {Y : ι → Track α}
variable {N B A : ℕ}

open Agreement

/-- Each of the parameters h, N and b is fixed before M or the
graph is specified. The two sides can take values in the same type.
Only vertices incident to an edge enter the bound. -/
theorem iterated (r k : ℕ) :
    ∃ h N b L : ℕ, ∀ {α β : Type} {V : Bool → α → β} {E : Finset α}
      {C : Fin b → α → α → Prop} {Y : Fin b → Track α} {M : ℕ},
      Tournament C → Tested V E univ N k C Y h M →
      E.card ≤ L*(steps r M+1)*((E.image (V false)).card + (E.image (V true)).card) := by
  let b := layers k (r+1) + 1
  obtain ⟨L,l⟩ := fixed (Fintype.card (Fin b)) r
  refine ⟨depth (r+1),sample (r+1),b,L,?_⟩
  intro α β V E C Y M t y
  have x : layers k (r+1) < (univ : Finset (Fin b)).card := by
    rw [card_univ,Fintype.card_fin]; exact Nat.lt_succ_self _
  exact Thin.mono (count t y x) (l M)

end
end Voronoi.Compression
