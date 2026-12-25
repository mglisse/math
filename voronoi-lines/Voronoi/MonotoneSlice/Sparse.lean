import Voronoi.MonotoneSlice.Selection

/-!
# An orientation bound for straight scenes
-/

namespace Voronoi.MonotoneSlice

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap Reach Interleave OrderedLayers
open scoped Classical
noncomputable section

variable {α β : Type} {k r n b h : ℕ}
variable {V : Bool → α → β} {E F : Finset α}
variable {a : Bool} {e f : α} {X : Fin b → Scene β h} {W : Finset (Fin b)}

open Exponent Exponent.Count

def fee (b k r : ℕ) := 2*toll b k r + 2*toll b k r

variable [Fintype β] [DecidableEq β] {G : β → β → Prop} {left : β → Prop}
variable {Y : Fin b → Scene β h} {q : ℕ}

/-- Each pair of labels changes order at most once. -/
theorem finish (c : Checks Y G k) (st : Straight Y)
    (cap : 2^h ≤ Towers.tower r) (big : need k r ≤ b)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (inc : ∀ ⦃x y⦄, G x y → ∀ t, (Y t).r x < (Y t).r y) :
    Sparse univ G q (fee b k r) := by
  let V (t : Bool) (e : Sweep.Edges G) := if t then e.val.2 else e.val.1
  have s : SimplePair (V false) (V true) univ :=
    fun _ _ _ _ a b => Subtype.ext (Prod.ext a b)
  have g : Good Y V univ k := fun e f _ _ => c e.property f.property
  have y : Charged univ (V false) (V true) (2*toll b k r) :=
    peel fun _ sub => MonotoneSlice.select (X:=Y) (V:=V) (k:=k)
      (fun _ _ m n => g (sub m) (sub n)) (restricted s sub)
      (fun t e _ => inc e.property t) st cap big
  exact y.sparse lr (fun i j e => ⟨⟨(i,j),e⟩,mem_univ _,rfl,rfl⟩)

end
end Voronoi.MonotoneSlice
