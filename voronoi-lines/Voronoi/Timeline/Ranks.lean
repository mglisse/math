import Voronoi.Timeline.Basic

/-!
# Paying for repeated occurrences at a single endpoint
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

def position (p : Finset ι) (i : ι) : ℕ :=
  2 * (p.filter (· ≤ i)).card + if i ∈ p then 0 else 1

theorem Separated.increasing {s p : Finset ι} (h : Separated s p) :
    StrictMonoOn (position p) (↑s : Set ι) := by
  intro i hi j hj ij
  have sub : p.filter (· ≤ i) ⊆ p.filter (· ≤ j) := by
    intro x hx
    obtain ⟨m,l⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,l.trans ij.le⟩
  have large (q : ι) (m : q ∈ p) (a : i < q) (b : q ≤ j) :
      position p i < position p j := by
    have d := card_lt_card (ssubset_iff_of_subset sub |>.mpr
      ⟨q,mem_filter.mpr ⟨m,b⟩,fun g => a.not_ge (mem_filter.mp g).2⟩)
    unfold position
    split_ifs <;> omega
  by_cases q : j ∈ p
  · exact large _ q ij le_rfl
  obtain ⟨v,m,l,r⟩ := h i hi j hj ij
  rcases l.eq_or_lt with rfl|a
  · have := card_le_card sub
    simp only [position,if_pos m,if_neg q]
    omega
  exact large _ m a r

theorem Separated.bound {s p : Finset ι} (h : Separated s p) :
    s.card ≤ 2 + 2 * p.card := by
  rw [← card_range (2 + 2 * p.card)]
  refine card_le_card_of_injOn _ ?_ h.increasing.injOn
  intro i _
  apply mem_range.mpr
  have := card_le_card (filter_subset (· ≤ i) p)
  unfold position
  split <;> omega

theorem zero_limit (a : Limit E A 0 D) : Cheap E D :=
  a E Subset.rfl ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem base (m : ℕ) : Estimate 0 m 2 2 := by
  intro α ι _ _ E A P T D _ _ _ l c
  calc
    mass E A ≤ ∑ e ∈ E, (2 + 2 * min (P e.1).card (P e.2).card) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨u,v⟩ := c e he
      have := u.bound
      have := v.bound
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum, sum_const, smul_eq_mul, mul_comm E.card, mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (zero_limit l fun x => (P x).card)) _

theorem singleton (b X Y : ℕ) (p : 1 ≤ X) : Estimate b 1 X Y := by
  intro α ι _ _ E A P T D w sub _ _ _
  calc
    mass E A ≤ ∑ _e ∈ E, X :=
      sum_le_sum fun e he => (card_le_card (sub _ he)).trans (w.trans p)
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm E.card]; omega

end
end Voronoi.Timeline
