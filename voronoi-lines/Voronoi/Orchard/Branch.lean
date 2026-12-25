import Voronoi.Orchard.Path

/-!
# The height list of a single chain
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

variable {x : Point M} {v : Chain M}

def Forked (A : Finset ℕ) (x : Point M) (i : ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b ≤ M ∧ index a b = i ∧ row i a = row i x.val

theorem Forked.occupied (f : Forked A x i) : Occupied A x i := by
  obtain ⟨_,m,_,_,l,h,_,e⟩ := f
  exact located m (l.le.trans h) e

theorem Forked.index_mem (f : Forked A x i) : i ∈ Agreement.indices A := by
  obtain ⟨_,m,_,n,_,_,rfl,_⟩ := f
  exact Agreement.index_mem m n

theorem Forked.finer (f : Forked A x i) {y : Point M} (e : row i y.val = row i x.val) :
    (grid M).bin (entries M A) () i y ≠ (grid M).bin (entries M A) () (i+1) y := by
  obtain ⟨a,m,b,n,l,h,rfl,s⟩ := f
  have g := divides l
  let z : Point M := ⟨a,by omega⟩
  let w : Point M := ⟨b,by omega⟩
  have p := s.trans e.symm
  have u : z ∈ (grid M).bin (entries M A) () (index a b+1) y :=
    ((grid M).member _).mpr ⟨entry.mpr m,cell.mpr p⟩
  have t : w ∈ (grid M).bin (entries M A) () (index a b+1) y :=
    ((grid M).member _).mpr ⟨entry.mpr n,cell.mpr (g.1.symm.trans p)⟩
  intro eq
  rw [← eq] at u t
  exact g.ne le_rfl (center.mp ((((grid M).member _).mp u).2.trans
    (((grid M).member _).mp t).2.symm))

def levelsOf (L : Finset ℕ) := L.image (fun i => i-1)

def ordinary (A : Finset ℕ) (v : Chain M) :=
  levelsOf ((grid M).branches (entries M A) v)

theorem Forked.record (f : Forked A x i) : i ∈ ordinary A (name A x i) := by
  have h := f.occupied
  have d := f.finer (h.row_eq le_rfl)
  have z : (grid M).bin (entries M A) () (i+1-1) (ref (name A x i)) ≠
      (grid M).bin (entries M A) () (i+1) (ref (name A x i)) := d
  exact mem_image.mpr ⟨i+1,mem_filter.mpr ⟨(grid M).change_level _ z,
    (grid M).good _ h,(grid M).located _ h,z⟩,rfl⟩

theorem Occupied.record (o : Occupied A x i) (h : i ≤ j) (f : Forked A x j)
    (e : depthRank A x i = depthRank A x j) : j ∈ ordinary A (name A x i) :=
  (o.stable h e).symm ▸ f.record

end
end Voronoi.Orchard
