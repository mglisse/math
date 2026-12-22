import Voronoi.Forks.Tree

/-!
# Paying once per pair and color
-/

namespace Voronoi.Forks

open Finset Exponent
open scoped Classical
noncomputable section

variable {ι : Type} {M N : Finset (Finset ι)} {i j k : Finset ι}
variable {Q : Finset ι → ι → R3} {d t : Finset ι → ℝ} {K : ℝ} {n m : ℕ}

variable [DecidableEq ι] {c : Finset ι → ℕ} {C : ℝ}

/-- Count only the colors actually seen on each unordered pair. -/
def charge (M : Finset (Finset ι)) (c : Finset ι → ℕ) :=
  ∑ e ∈ M.biUnion (fun i => i.powersetCard 2),
    ((M.filter fun i => e ⊆ i).image c).card

theorem charges :
    (∑ b ∈ M.image c,
      ((M.filter fun i => c i = b).biUnion fun i => i.powersetCard 2).card) =
      charge M c := by
  let V := M.image c
  let W := M.biUnion fun i => i.powersetCard 2
  have slice (b : ℕ) :
      ((M.filter fun i => c i = b).biUnion fun i => i.powersetCard 2).card =
      ∑ e ∈ W, if b ∈ (M.filter fun i => e ⊆ i).image c then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply congrArg Finset.card
    ext e
    simp only [W,mem_filter,mem_biUnion,mem_image,mem_powersetCard]
    constructor
    · rintro ⟨i,⟨mi,r⟩,s,t⟩
      exact ⟨⟨i,mi,s,t⟩,i,⟨mi,s⟩,r⟩
    rintro ⟨⟨_,_,_,t⟩,i,⟨mi,s⟩,r⟩
    exact ⟨i,⟨mi,r⟩,s,t⟩
  simp_rw [slice]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply congrArg Finset.card
  exact filter_mem_eq_inter.trans
    (Finset.inter_eq_right.mpr (image_mono c (filter_subset _ _)))

theorem count (test : ∀ b, ((M.filter fun i => c i = b).card:ℝ) ≤
    C * (((M.filter fun i => c i = b).biUnion fun i => i.powersetCard 2).card:ℝ)) :
    (M.card:ℝ) ≤ C * (charge M c:ℝ) := by
  have h := sum_le_sum (s:=M.image c) fun b _ => test b
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_sum,charges,
    sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by
      exact fun _ h => mem_image_of_mem c h)] at h
  exact h

theorem charge_le (h : ∀ i ∈ M, c i < n) :
    charge M c ≤ n * (M.biUnion (fun i => i.powersetCard 2)).card := by
  rw [mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro e _
  rw [← card_range n]
  apply card_le_card
  intro b m
  obtain ⟨i,mi,rfl⟩ := mem_image.mp m
  exact mem_range.mpr (h _ (mem_filter.mp mi).1)

end
end Voronoi.Forks
