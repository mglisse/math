import Voronoi.PlaneCopies.Fees
import Voronoi.ThinCodes.Bound
import Voronoi.ShortCore.Parts
import Voronoi.Overlay.Pieces

/-!
# An ordered table of marks on a graph of copies
-/

namespace Voronoi.LocalKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}

/-- Edge labels, core marks and later observations. -/
structure Rows (α Z : Type) (n : ℕ) where
  l : Z → α × α
  C : Z → Finset α
  X : Fin n → Z → Finset α

variable {T : Rows α Z n}

def Rows.pick (T : Rows α Z n) (f : Fin m ↪o Fin n) : Rows α Z m :=
  ⟨T.l,T.C,fun i => T.X (f i)⟩

/-- Only the incidence relation enters the combinatorial part of the test. -/
structure Marked (M : Finset (Finset α)) (T : Rows α Z n)
    (V : Bool → Z → β) (E : Finset Z) (L : ℕ) : Prop where
  copies : Bounded V T.l E L
  core : ∀ e ∈ E, T.C e ∈ occurrences M (T.l e)
  step : ∀ e ∈ E, ∀ i, T.X i e ∈ occurrences M (T.l e)

namespace Marked

variable (r : Marked M T V E L)
include r

theorem sub (s : F ⊆ E) : Marked M T V F L :=
  ⟨r.copies.sub s,fun _ l => r.core _ (s l),fun _ l => r.step _ (s l)⟩

theorem pick (f : Fin m ↪o Fin n) : Marked M (T.pick f) V E L :=
  ⟨r.copies,r.core,fun _ l i => r.step _ l (f i)⟩

theorem enlarge (s : M ⊆ N) : Marked N T V E L :=
  ⟨r.copies,fun _ l => occurrences_sub s _ (r.core _ l),
    fun _ l i => occurrences_sub s _ (r.step _ l i)⟩

theorem mem (w : e ∈ E) : T.C e ∈ M := (mem_occurrences.mp (r.core e w)).1
theorem next (w : e ∈ E) (i) : T.X i e ∈ M := (mem_occurrences.mp (r.step e w i)).1

end Marked

end
end Voronoi.LocalKeys
