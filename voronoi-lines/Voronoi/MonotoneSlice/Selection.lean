import Voronoi.MonotoneSlice.Order

/-!
# Counting the graph after selecting the common sign
-/

namespace Voronoi.MonotoneSlice

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap Reach Interleave OrderedLayers
open scoped Classical
noncomputable section

variable {α β : Type} {k r n b h : ℕ}
variable {V : Bool → α → β} {E F : Finset α}
variable {a : Bool} {e f : α} {X : Fin b → Scene β h} {W : Finset (Fin b)}

def budget (k r : ℕ) := FixedOrder.layers (Interleave.loss k (22*r+5)) r
def need (k r : ℕ) := 36*36 * (2*(4*budget k r)+1)
def amount (k r : ℕ) := OrderedLayers.cost (4*budget k r+1) r (2*(4*budget k r+1)+1)
def bill (b k r : ℕ) := 2^b * Fintype.card Bool * amount k r
def toll (b k r : ℕ) := expand b (expand b (bill b k r))

theorem enough (s : need k r ≤ b) (p : b ≤ (36*36)*n) :
    Fintype.card Bool * (4*budget k r) < n := by
  rw [Fintype.card_bool]
  unfold need at s
  omega

theorem select (g : Good X V E k) (s : SimplePair (V false) (V true) E)
    (up : ∀ i, Up (X i) (V false) (V true) E)
    (st : Straight X) (cap : 2^h ≤ Towers.tower r) (big : need k r ≤ b) :
    ThinAt V E (toll b k r) := by
  have v : need k r ≤ Fintype.card (Fin b) := by simpa using big
  suffices ThinAt V E (toll (Fintype.card (Fin b)) k r) by simpa using this
  refine Compression.references (W:=univ) (wins (heights X V)) ?_
  intro F U _ l _ R _ p
  rw [card_univ] at l
  refine one_color (Interleave.tint X V R) (enough v l) ?_
  intro S sz W wu many τ w
  have q := p.subgraph sz wu
  exact OrderedLayers.crossing cap (V:=V) (D:=heights X V) (E:=S) (W:=W)
    (fun _ _ m _ n => once st up s (q.sub m) (q.sub n)) many (protect g s up q w)

end
end Voronoi.MonotoneSlice
