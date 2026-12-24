import Voronoi.Agreement.Size

/-!
# A dyadic scale comes from a gap between consecutive proposals
-/

namespace Voronoi.CompactCuts

open Finset Agreement Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

theorem unique (p : Divide a b i) (q : Divide a b j) : i = j := by
  rcases lt_trichotomy i j with x|e|x
  · exact (q.ne x p.1).elim
  · exact e
  · exact (p.ne x q.1).elim

theorem none (h : b ≤ a) : index a b = 0 := by
  apply dif_neg
  rintro ⟨i,u,v,w⟩
  rw [u] at v
  omega

def previous (A : Finset ℕ) (j : ℕ) :=
  if h : (A.filter fun i => i < j).Nonempty then (A.filter fun i => i < j).max' h else j

theorem lowest (h : A.Nonempty) : index (previous A (A.min' h)) (A.min' h) = 0 := by
  have p : ¬(A.filter fun i => i < A.min' h).Nonempty := by
    rintro ⟨i,t⟩
    obtain ⟨u,v⟩ := mem_filter.mp t
    exact v.not_ge (min'_le _ _ u)
  rw [previous,dif_neg p,none le_rfl]

theorem prev (a : i ∈ A) (b : i < j) :
    previous A j ∈ A ∧ i ≤ previous A j ∧ previous A j < j := by
  have m : i ∈ A.filter (fun i => i<j) := mem_filter.mpr ⟨a,b⟩
  have g : (A.filter fun i => i < j).Nonempty := ⟨i,m⟩
  rw [previous,dif_pos g]
  have r := mem_filter.mp (max'_mem _ g)
  exact ⟨r.1,le_max' _ _ m,r.2⟩

end
end Voronoi.CompactCuts
