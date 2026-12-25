import Voronoi.Orchard.Cost

/-!
# Two ways to expose cuts along a path
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

/-- Proposals on a line and the cuts that are available on it. -/
structure View where
  active : ℕ → Prop
  seen : ℕ → Prop

def Fixed (v : View) (F : Rule) (i j : ℕ) :=
  ∃ S, (∀ t, i ≤ t → t ∈ F S → v.seen t) ∧
    ∀ t, i ≤ t → t ≤ j → v.active t → t ∈ S

/-- On a segment of constant rank use the first rule on all branchings.
While the rank stays in one band, the second rule can use its changes. -/
structure Panel (v : View) (F G : Rule) (r a : ℕ) where
  rank : ℕ → ℕ
  band : ℕ → ℕ
  mono : Monotone rank
  up : Monotone band
  room : ∀ i, band i ≤ r+1
  fixed : ∀ i j, a ≤ i → i ≤ j → rank i = rank j → Fixed v F i j
  varying : ∀ i j, a ≤ i → i ≤ j → band i = band j →
    ∃ S, (∀ t, i ≤ t → t ∈ G S → v.seen t) ∧
      ∀ p q, i ≤ p → p ≤ q → q ≤ j → rank p < rank q → ∃ t ∈ S, p < t ∧ t ≤ q

def along (A T : Finset ℕ) (x : Point M) : View :=
  ⟨Forked A x,Seen T x.val⟩

variable {F : Rule} {x : Point M}

theorem first_line (o : Occupied A x i) (j r : ℕ) :
    Fixed (along A (Agreement.cuts (r+1) M A) x) (Agreement.cuts r (bits M)) i j :=
  ⟨Agreement.indices A,fun _ l m => expensive o l m,
    fun _ _ _ a => Forked.index_mem a⟩

def panel (o : Occupied A x a) (F : Rule) (r : ℕ) :
    Panel (along A (make r M F A) x) F (Agreement.cuts r (bits M)) r a where
  rank := depthRank A x
  band := step r M ∘ depthRank A x
  mono := rank_mono A x
  up := (step_mono ..).comp (rank_mono A x)
  room _ := step_room ..
  fixed i j lo _ e := by
    have d := o.mono lo
    refine ⟨ordinary A (name A x i),fun _ h m => d.seen h (mem_union_left _ m),?_⟩
    intro t h l m
    exact d.record h m (le_antisymm (rank_mono _ _ h) ((rank_mono _ _ l).trans_eq e.symm))
  varying i j lo _ e := by
    have d := o.mono lo
    refine ⟨changes r A (name A x i),fun _ h m => d.seen h (mem_union_right _ m),?_⟩
    intro p q h l u m
    have b := (step_mono r M).comp (rank_mono A x)
    exact d.change h l (le_antisymm (b (h.trans l)) ((b u).trans_eq e.symm)) m

end
end Voronoi.Orchard
