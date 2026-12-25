import Voronoi.Orchard.Cells

/-!
# Ranks on a path through the dyadic tree
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

variable {x : Point M} {v : Chain M}

def Occupied (A : Finset ℕ) (x : Point M) (i : ℕ) :=
  ((grid M).bin (entries M A) () (i+1) x).Nonempty

def depthRank (A : Finset ℕ) (x : Point M) (i : ℕ) :=
  (grid M).rank (entries M A) () (i+1) x

def name (A : Finset ℕ) (x : Point M) (i : ℕ) : Chain M :=
  (grid M).tag (entries M A) () (i+1) x

theorem located (m : a ∈ A) (q : a ≤ M) (e : row i a = row i x.val) : Occupied A x i :=
  ⟨⟨a,by omega⟩,((grid M).member _).mpr ⟨entry.mpr m,cell.mpr e⟩⟩

theorem Occupied.mono (o : Occupied A x i) (h : i ≤ j) : Occupied A x j :=
  Finset.Nonempty.mono ((grid M).grow_bin _ _ _ (Nat.succ_le_succ h)) o

theorem rank_mono (A : Finset ℕ) (x : Point M) : Monotone (depthRank A x) :=
  fun _ _ h => (grid M).rank_mono _ _ _ (Nat.succ_le_succ h)

theorem rank_room (A : Finset ℕ) (x : Point M) (j : ℕ) :
    depthRank A x j < bits M + 1 := Recursive.all_ranks (size M) _

theorem Occupied.tier_eq (o : Occupied A x i) :
    tier (name A x i).2 = depthRank A x i := (grid M).tag_tier _ o

theorem Occupied.row_eq (o : Occupied A x i) (h : i ≤ j) :
    row j (ref (name A x i)).val = row j x.val :=
  later (cell.mp ((grid M).loc _ o)) h

theorem Occupied.stable (o : Occupied A x i) (h : i ≤ j)
    (e : depthRank A x i = depthRank A x j) :
    name A x i = name A x j :=
  (grid M).stable _ o (Nat.succ_le_succ h) rfl e

theorem Occupied.rank_eq (o : Occupied A x i) (h : i ≤ j) :
    (grid M).rank (entries M A) (name A x i).1 (j+1) (ref (name A x i)) =
      depthRank A x j :=
  congrArg tier ((grid M).same_bin (entries M A) (cell.mpr (o.row_eq h)))

end
end Voronoi.Orchard
