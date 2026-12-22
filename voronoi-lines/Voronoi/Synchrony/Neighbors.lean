import Voronoi.Synchrony.Cuts

/-!
# Crossing gaps between consecutive entries of two lists
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

def after (A : Finset ℕ) (s : ℕ) := sInf {t | t ∈ A ∧ s < t}

theorem after_bounds (u : d ∈ A) (v : s < d) :
    after A s ∈ A ∧ s < after A s ∧ after A s ≤ d :=
  have k := Nat.sInf_mem (show {t | t ∈ A ∧ s < t}.Nonempty from ⟨d,u,v⟩)
  ⟨k.1,k.2,Nat.sInf_le (show d ∈ {t | t ∈ A ∧ s < t} from ⟨u,v⟩)⟩

theorem before (lo : a ∈ A) (hi : c ∈ A) (s : a ≤ b) (t : b < c) :
    ∃ x ∈ A, a ≤ x ∧ x ≤ b ∧ after A x = after A b := by
  let L := A.filter (· ≤ b)
  obtain ⟨x,m,p⟩ := exists_max_image L id ⟨a,mem_filter.mpr ⟨lo,s⟩⟩
  obtain ⟨x₁,x₂⟩ := mem_filter.mp m
  have v := after_bounds hi (x₂.trans_lt t)
  have w := after_bounds hi t
  refine ⟨x,x₁,p _ (mem_filter.mpr ⟨lo,s⟩),x₂,le_antisymm ?_ ?_⟩
  · exact (after_bounds w.1 (x₂.trans_lt w.2.1)).2.2
  exact (after_bounds v.1 (lt_of_not_ge (fun z =>
    v.2.1.not_ge (p _ (mem_filter.mpr ⟨v.1,z⟩))))).2.2

/-- Starting with a ≤ b < c ≤ d in alternating lists, shorten both
intervals until their ends are consecutive entries of the respective lists. -/
theorem crossing (aa : a ∈ A) (cc : c ∈ A) (bb : b ∈ B) (dd : d ∈ B)
    (s : a ≤ b) (t : b < c) (u : c ≤ d) :
    ∃ x ∈ A, ∃ y ∈ B, a ≤ x ∧ x ≤ y ∧ y < after A x ∧ after A x ≤ after B y ∧
      after B y ≤ d := by
  obtain ⟨x,m,v,w,g⟩ := before aa cc s t
  have l := (after_bounds cc t).2
  obtain ⟨y,r,p⟩ := exists_max_image (B.filter (· < after A b)) id
    ⟨b,mem_filter.mpr ⟨bb,l.1⟩⟩
  obtain ⟨m',z⟩ := mem_filter.mp r
  have h := after_bounds dd (z.trans_le (l.2.trans u))
  refine ⟨x,m,y,m',v,w.trans (p _ (mem_filter.mpr ⟨bb,l.1⟩)),?_⟩
  rw [g]
  exact ⟨z,le_of_not_gt (fun e => h.2.1.not_ge (p _ (mem_filter.mpr ⟨h.1,e⟩))),h.2.2⟩

end
end Voronoi.Synchrony
