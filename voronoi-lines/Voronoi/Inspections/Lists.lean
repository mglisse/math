import Voronoi.Inspections.Degree
import Voronoi.Agreement.Common

/-!
# Alternating subsequences between the endpoints of each live interval
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

open Agreement

/-- A fixed neighbor supplying the list at a left vertex. -/
def partner (p : Plan A F m) (u : A × F) :=
  (u.1,(p.link u.1 u.1).symm u.2)

theorem isMate (p : Plan A F m) (u : A × F) : mates p.link u (partner p u) :=
  (p.link _ _).apply_symm_apply _

def entries (p : Plan A F m) (v : A × F) (n : ℕ) :=
  (range n).image (fun i => p.visit v (i+1))

def pick (p : Plan A F m) (u v : A × F) (i : ℕ) :=
  if i % 2 = 0 then partner p u else v

theorem picked (a : mates p.link u v) (i : ℕ) :
    mates p.link u (pick p u v i) := by
  unfold pick
  split
  · exact isMate p u
  · exact a

def sample (p : Plan A F m) (u v : A × F) (i : ℕ) :=
  p.visit (pick p u v i) (i+1)

theorem rising (a : mates p.link u v) (h : n+2 ≤ m) : Rising n (sample p u v) :=
  fun i j l z => p.separate (picked a i) (picked a j) (by omega) (by omega)

theorem alternate (p : Plan A F m) (u v : A × F) (n : ℕ) :
    Alternate n (entries p (partner p u) n) (entries p v n) (sample p u v) := by
  intro i h
  unfold sample pick entries
  split <;> exact mem_image_of_mem _ (mem_range.mpr h)

theorem inside (a : mates p.link u v) (h : n+2 ≤ m)
    {C D : Finset ℕ} (g : Agreed n (sample p u v) C D) :
    ∃ t ∈ C, t ∈ D ∧ present p.visit m t v := by
  obtain ⟨t,c,d,i,l,j,r,e,k⟩ := g
  exact ⟨t,c,d,(p.separate a (picked a i) (by omega : 0 < i+1) (by omega)).le.trans e,
    k.trans (p.separate (picked a j) a (by omega : j+1 < m-1) (by omega)).le⟩

end
end Voronoi.Inspections
