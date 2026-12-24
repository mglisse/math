import Voronoi.Columns.Marks

/-!
# Merging consecutive sets of symbols
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

def merge (t : ℕ) (F : ℕ → Finset α) (k : ℕ) :=
  (Ico (k*t) ((k+1)*t)).biUnion F

theorem mem_merge : a ∈ merge t F k ↔ ∃ j, k*t ≤ j ∧ j < (k+1)*t ∧ a ∈ F j := by
  simp only [merge,mem_biUnion,mem_Ico,and_assoc]

theorem right_end (k : i < b) (t : ℕ) : (i+1)*t ≤ b*t := Nat.mul_le_mul_right _ k

theorem left_end (k : i < b) (t : ℕ) : i*t+t ≤ b*t := by
  rw [← Nat.succ_mul]
  exact right_end k t

theorem Covers.merge (f : Covers (b*t) S F) : Covers b S (merge t F) := by
  intro i hi a ha
  obtain ⟨j,_,hj,m⟩ := mem_merge.mp ha
  exact f j (hj.trans_le (right_end hi _)) m

theorem Marked.mono (g : Marked s b S F) (e : T ⊆ S) (v : ∀ i < b, G i ⊆ F i) :
    Marked s b T G := by
  intro a ha c hc ne
  obtain ⟨D,r,h⟩ := g a (e ha) c (e hc) ne
  exact ⟨D,r,fun i hi u j hj w => h _ hi (v _ hi u) _ hj (v _ hj w)⟩

theorem Marked.merge (g : Marked s (b*t) S F) : Marked s b S (merge t F) := by
  intro a ha c hc ne
  obtain ⟨D,r,h⟩ := g a ha c hc ne
  refine ⟨D.image (fun i => i/t),card_image_le.trans r,?_⟩
  intro i hi u j hj w
  obtain ⟨x,lx,hx,mx⟩ := mem_merge.mp u
  obtain ⟨y,ly,hy,my⟩ := mem_merge.mp w
  obtain ⟨z,m,l,p⟩ := h _ (hx.trans_le (right_end hi _)) mx _ (hy.trans_le (right_end hj _)) my
  have dx := Nat.div_eq_of_lt_le lx hx
  have dy := Nat.div_eq_of_lt_le ly hy
  refine ⟨z/t,mem_image.mpr ⟨z,m,rfl⟩,?_,?_⟩
  · rcases le_total x y with q|q
    · rw [min_eq_left q] at l
      exact (min_le_left _ _).trans (dx.symm.le.trans (Nat.div_le_div_right l))
    · rw [min_eq_right q] at l
      exact (min_le_right _ _).trans (dy.symm.le.trans (Nat.div_le_div_right l))
  · rcases le_total x y with q|q
    · rw [max_eq_right q] at p
      exact (Nat.div_le_div_right p).trans (dy.le.trans (le_max_right _ _))
    · rw [max_eq_left q] at p
      exact (Nat.div_le_div_right p).trans (dx.le.trans (le_max_left _ _))

theorem groups (b t : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (b*t), f i) = ∑ k ∈ range b, ∑ i ∈ range t, f (k*t+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem mass_groups (b t : ℕ) (F : ℕ → Finset α) :
    mass (b*t) F = ∑ k ∈ range b, mass t (fun i => F (k*t+i)) := groups b t _

theorem in_group (l : i < t) (m : a ∈ F (k*t+i)) : a ∈ merge t F k :=
  mem_merge.mpr ⟨_,Nat.le_add_right _ _,by rw [Nat.succ_mul]; omega,m⟩

end
end Voronoi.Columns
