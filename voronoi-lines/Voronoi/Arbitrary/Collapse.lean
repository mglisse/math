import Voronoi.Arbitrary.Losses

/-!
# Merging input labels that define identical distance functions
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem same_direction {a b : Site R3} (e : ¬ |inner ℝ a.u b.u| < 1) :
    a.u = b.u ∨ a.u = -b.u := by
  have g : inner ℝ a.u b.u ≤ -1 ∨ 1 ≤ inner ℝ a.u b.u := by
    rw [abs_lt] at e
    by_cases h : -1 < inner ℝ a.u b.u
    · exact .inr (le_of_not_gt fun t => e ⟨h,t⟩)
    · exact .inl (le_of_not_gt h)
  rcases g with h|h
  · right
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_add_sq_real,a.unit,b.unit]
    linarith only [h,abs_le.mp (show |inner ℝ a.u b.u| ≤ 1 by
      simpa only [a.unit,b.unit,one_mul] using abs_real_inner_le_norm a.u b.u)]
  · left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,a.unit,b.unit]
    linarith only [h,abs_le.mp (show |inner ℝ a.u b.u| ≤ 1 by
      simpa only [a.unit,b.unit,one_mul] using abs_real_inner_le_norm a.u b.u)]

theorem distinct_of_injective (h : Function.Injective fun i => (L i).score) : Distinct L := by
  intro i j d x a
  by_contra b
  apply d
  apply h
  have z : (L i).score x = (L j).score x := by rw [← (L i).power,← (L j).power,a]
  funext y
  have m : (L i).score (x+(1:ℝ) • (y-x)) = (L j).score (x+(1:ℝ) • (y-x)) := by
    rw [expand_score,expand_score,a,z]
    rcases same_direction b with p|p
    · rw [p]
    · rw [p,inner_neg_left]
      ring
  simpa only [one_smul,add_sub_cancel] using m

variable {β : Type} [Fintype α] [Fintype β] {M : β → Site R3} {f : α → β}

theorem win_project (onto : Function.Surjective f) (e : ∀ i, (L i).score = (M (f i)).score) :
    i ∈ winners L x ↔ f i ∈ winners M x := by
  rw [exact_winners L x i,exact_winners M x (f i)]
  constructor
  · intro h j
    obtain ⟨k,rfl⟩ := onto j
    rw [← e,← e]
    exact h k
  · intro h j
    rw [e,e]
    exact h (f j)

theorem project_le (onto : Function.Surjective f) (e : ∀ i, (L i).score = (M (f i)).score) :
    Fintype.card (Cell L) ≤ Fintype.card (Cell M) := by
  let G (C : Cell L) := Cell.of_win (exact_winners M C.rep)
  have m (C : Cell L) : C.rep ∈ (G C).part := (exact_winners M C.rep).mem
  have p (C : Cell L) : (G C).part ⊆ C.part := by
    apply C.move C.inside (G C).pre (m C)
    intro z hz
    have q : winners M z = winners M C.rep := winners_eq ((G C).exact_at hz)
    have r : winners L z = winners L C.rep := by
      ext i
      rw [win_project onto e,win_project onto e,q]
    rw [← winners_eq C.win,← r]
    exact exact_winners _ _
  apply Fintype.card_le_of_injective G
  intro C D u
  exact Cell.common (p C (by rw [u]; exact m D)) D.inside

theorem collapse [Nonempty α] (L : α → Site R3) :
    ∃ (ι : Type) (_ : Fintype ι), 1 ≤ Fintype.card ι ∧ Fintype.card ι ≤ Fintype.card α ∧
      ∃ M : ι → Site R3, Distinct M ∧ Fintype.card (Cell L) ≤ Fintype.card (Cell M) := by
  let scores (i) := (L i).score
  let ι := ↥(Set.range scores)
  let f : α → ι := Set.rangeFactorization scores
  have onto : Function.Surjective f := Set.rangeFactorization_surjective
  choose g h using (show ∀ j, ∃ i, f i = j from onto)
  let M := fun j => L (g j)
  have p (j : ι) : (M j).score = j.val := congrArg Subtype.val (h j)
  have inj : Function.Injective (fun j => (M j).score) := by
    intro i j e
    exact Subtype.ext ((p i).symm.trans (e.trans (p j)))
  haveI : Nonempty ι := Nonempty.map f inferInstance
  exact ⟨ι,inferInstance,Fintype.card_pos,Fintype.card_le_of_surjective f onto,
    M,distinct_of_injective inj,project_le onto fun i => (p (f i)).symm⟩

end Voronoi.Arbitrary
