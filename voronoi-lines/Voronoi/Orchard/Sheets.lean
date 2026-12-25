import Voronoi.Orchard.Changes

/-!
# Lifting candidate heights to actual cuts
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

abbrev Rule := Finset ℕ → Finset ℕ

/-- All three boundaries of the block of height j containing x. -/
def post (x : ℕ) (T : Finset ℕ) :=
  T.biUnion fun j => boundaries j (row j x)

def Seen (T : Finset ℕ) (x j : ℕ) := boundaries j (row j x) ⊆ T

theorem post_size (x : ℕ) (T : Finset ℕ) : (post x T).card ≤ T.card * 3 :=
  Exponent.Storage.union_card_le _ _ fun _ _ => boundaries_size ..

theorem seen_post (h : i ∈ A) (e : row i a = row i b) : Seen (post a A) b i := by
  intro t m
  rw [← e] at m
  exact mem_biUnion.mpr ⟨i,h,m⟩

theorem Seen.mono {S T : Finset ℕ} (a : Seen S i j) (l : S ⊆ T) : Seen T i j :=
  Subset.trans a l

/-- Each chain contributes a linear list on the ordinary branchings and
a possibly much larger list on the changes of rank on the way to it. -/
def queries (r : ℕ) (F : Rule) (A : Finset ℕ) (v : Chain M) :=
  F (ordinary A v) ∪ Agreement.cuts r (bits M) (changes r A v)

def make (r M : ℕ) (F : Rule) (A : Finset ℕ) :=
  A ∪ (univ : Finset (Chain M)).biUnion fun v => post (ref v).val (queries r F A v)

variable {F : Rule} {x : Point M}

theorem Occupied.seen (o : Occupied A x i) (h : i ≤ j)
    (m : j ∈ queries r F A (name A x i)) : Seen (make r M F A) x.val j := by
  apply (seen_post m (o.row_eq h)).mono
  intro t p
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,p⟩)

/-- The expensive rule can use every proposal as a reference. -/
theorem expensive (o : Occupied A x i) (h : i ≤ j)
    (m : j ∈ Agreement.cuts r (bits M) (Agreement.indices A)) :
    Seen (Agreement.cuts (r+1) M A) x.val j := by
  obtain ⟨y,yv⟩ := o
  obtain ⟨a,b⟩ := ((grid M).member _).mp yv
  intro t p
  rw [← later (cell.mp b) h] at p
  exact Agreement.promote (entry.mp a) m p

end
end Voronoi.Orchard
