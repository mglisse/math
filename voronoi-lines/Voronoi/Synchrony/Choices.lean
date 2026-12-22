import Voronoi.Synchrony.Neighbors

/-!
# Four alternating times give a cut on two independently prepared lists
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

def ends (i x y : ℕ) := boundaries i (row i x) ∪ boundaries i (row i y)

def choices (h : ℕ) (A : Finset ℕ) :=
  A.biUnion fun x => (cuts h (index x (after A x))).biUnion fun l => ends l x (after A x)

def charge (k h : ℕ) := k*((bits h+1)*6)

theorem boundaries_size (i x : ℕ) : (boundaries i x).card ≤ 3 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ (card_singleton _).le)))

theorem choices_size (v : A.card ≤ k) (h : ℕ) : (choices h A).card ≤ charge k h := by
  refine (Storage.union_card_le _ _ ?_).trans (Nat.mul_le_mul_right _ v)
  intro x _
  refine (Storage.union_card_le _ _ ?_).trans (Nat.mul_le_mul_right _ (cuts_size h _))
  intro j _
  exact (card_union_le ..).trans (Nat.add_le_add (boundaries_size ..) (boundaries_size ..))

theorem common_row (x : Divide a c i) (y : Divide b d j)
    (s : a ≤ b) (t : b < c) (u : c ≤ d) (p : min i j ≤ l) :
    row l b = row l c := by
  rcases min_le_iff.mp p with h|h
  · exact (x.same s t.le h).symm.trans (x.same (s.trans_lt t).le le_rfl h)
  exact y.same t.le u h

theorem different (x : Divide a c i) (y : Divide b d j)
    (s : a ≤ b) (t : b < c) (u : c ≤ d) (p : l ≤ max i j) :
    a/2^l ≠ d/2^l := by
  intro z
  rcases le_max_iff.mp p with h|h
  · exact x.ne h (le_antisymm (Nat.div_le_div_right (s.trans_lt t).le)
      ((Nat.div_le_div_right u).trans z.ge))
  exact y.ne h (le_antisymm (Nat.div_le_div_right (t.trans_le u).le)
    (z.ge.trans (Nat.div_le_div_right s)))

theorem four (aa : a ∈ A) (cc : c ∈ A) (bb : b ∈ B) (dd : d ∈ B)
    (s : a ≤ b) (t : b < c) (u : c ≤ d) (size : d < 2^h) :
    ∃ k ∈ choices h A, k ∈ choices h B ∧ a < k ∧ k ≤ d := by
  obtain ⟨a',v,b',w,lo,f,g,j,hi⟩ := crossing aa cc bb dd s t u
  have x := divides (f.trans_lt g)
  have y := divides (g.trans_le j)
  obtain ⟨l,r,z,p,q⟩ := meet_cuts (x.before ((j.trans hi).trans_lt size) (f.trans_lt g)).le
    (y.before (hi.trans_lt size) (g.trans_le j)).le
  obtain ⟨k,m,g'⟩ := separate (different x y f g j q) (f.trans g.le) j
  refine ⟨k,mem_biUnion.mpr ⟨a',v,mem_biUnion.mpr ⟨l,r,mem_union_right _ m⟩⟩,
    mem_biUnion.mpr ⟨b',w,mem_biUnion.mpr ⟨l,z,mem_union_left _ ?_⟩⟩,
    lo.trans_lt g'.1,g'.2.trans hi⟩
  rw [common_row x y f g j p]
  exact m

end
end Voronoi.Synchrony
