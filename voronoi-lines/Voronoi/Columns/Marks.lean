import Voronoi.Ranges.Majorant

/-!
# Marking every interval between two symbols
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

/-- The order bound allowing sets at each index, with simultaneous
occurrences separated by a mark at their common position. -/
def Marked (s b : ℕ) (S : Finset α) (F : ℕ → Finset α) :=
  ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ∃ D : Finset ℕ, D.card ≤ s ∧
    ∀ i < b, a ∈ F i → ∀ j < b, c ∈ F j →
      ∃ z ∈ D, min i j ≤ z ∧ z ≤ max i j

def Covers (b : ℕ) (S : Finset α) (F : ℕ → Finset α) := ∀ i < b, F i ⊆ S

def mass (b : ℕ) (F : ℕ → Finset α) := ∑ i ∈ range b, (F i).card

/-- Charge A per symbol and p per position. -/
def Budget (s b A p : ℕ) :=
  ∀ ⦃α : Type⦄ (S : Finset α) (F : ℕ → Finset α), Covers b S F → Marked s b S F →
    mass b F ≤ A*S.card + b*p

theorem mass_le (f : ∀ i < b, (F i).card ≤ p) : mass b F ≤ b*p := by
  simpa only [card_range,smul_eq_mul] using
    sum_le_card_nsmul (range b) (fun i => (F i).card) p (fun i hi => f i (mem_range.mp hi))

theorem Budget.zero (b : ℕ) : Budget 0 b 0 1 := by
  intro α S F f g
  rw [zero_mul,zero_add]
  apply mass_le
  intro i hi
  apply card_le_one.mpr
  intro a ha c hc
  by_contra ne
  obtain ⟨D,l,h⟩ := g a (f i hi ha) c (f i hi hc) ne
  obtain ⟨z,m,_⟩ := h i hi ha i hi hc
  have := card_pos.mpr (show D.Nonempty from ⟨z,m⟩)
  omega

theorem Budget.trivial (b s : ℕ) : Budget s b b 0 := by
  intro α S F f _
  rw [mul_zero,add_zero]
  exact mass_le fun i h => card_le_card (f i h)

theorem Budget.weaken (g : Budget s b A p) (e : A ≤ B) (d : p ≤ q) :
    Budget s b B q := by
  intro α S F f l
  exact (g S F f l).trans (Nat.add_le_add (Nat.mul_le_mul_right _ e)
    (Nat.mul_le_mul_left _ d))

/-- The positions starting at d. Count only the symbols of T. -/
def part (F : ℕ → Finset α) (d : ℕ) (T : Finset α) (i : ℕ) := F (d+i) ∩ T

theorem covered (F : ℕ → Finset α) (T : Finset α) (d b : ℕ) :
    Covers b T (part F d T) := fun _ _ => inter_subset_right

theorem Marked.localize (g : Marked s b S F) (e : T ⊆ S) (v : d+t ≤ b)
    (l : ∀ a ∈ T, ∀ c ∈ T, a ≠ c →
       ∀ D : Finset ℕ, D.card ≤ s →
       (∀ i < b, a ∈ F i → ∀ j < b, c ∈ F j →
         ∃ z ∈ D, min i j ≤ z ∧ z ≤ max i j) →
       (D.filter (fun z => d ≤ z ∧ z < d+t)).card ≤ r) :
    Marked r t T (part F d T) := by
  intro a ha c hc ne
  obtain ⟨D,p,h⟩ := g a (e ha) c (e hc) ne
  refine ⟨(D.filter (fun z => d ≤ z ∧ z < d+t)).image (fun z => z-d),
    card_image_le.trans (l a ha c hc ne D p h),?_⟩
  intro i hi u j hj w
  obtain ⟨z,m,hz⟩ := h (d+i) (by omega) (mem_inter.mp u).1 (d+j) (by omega) (mem_inter.mp w).1
  exact ⟨z-d,mem_image.mpr ⟨z,mem_filter.mpr ⟨m,by omega⟩,rfl⟩,by omega⟩

theorem Marked.inside (g : Marked s b S F) (e : T ⊆ S) (v : d+t ≤ b) :
    Marked s t T (part F d T) :=
  g.localize e v fun _ _ _ _ _ _ p _ => (card_filter_le _ _).trans p

/-- One mark is reserved when the two symbols occur on the same side
outside the group. -/
theorem Marked.shorter (g : Marked (s+1) b S F) (e : T ⊆ S) (v : d+t ≤ b)
    (l : ∀ a ∈ T, ∀ c ∈ T, ∃ i < b, a ∈ F i ∧ ∃ j < b, c ∈ F j ∧
      (i < d ∧ j < d ∨ d+t ≤ i ∧ d+t ≤ j)) :
    Marked s t T (part F d T) := by
  apply g.localize e v
  intro a ha c hc _ D p h
  obtain ⟨i,hi,u,j,hj,w,r⟩ := l a ha c hc
  obtain ⟨z,m,hz⟩ := h i hi u j hj w
  have z' : z ∉ D.filter (fun z => d ≤ z ∧ z < d+t) :=
    fun mz => by have := (mem_filter.mp mz).2; omega
  exact Nat.le_of_lt_succ ((card_lt_card ⟨filter_subset _ _,fun f => z' (f m)⟩).trans_le p)

end
end Voronoi.Columns
