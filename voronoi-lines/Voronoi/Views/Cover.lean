import Voronoi.Views.Station
import Voronoi.Views.Origin

/-!
# Disjoint representatives at variable scales with one exact location for lookup
-/

namespace Voronoi.Views

open Finset
open scoped Classical
noncomputable section

variable {ι α β γ : Type} [PseudoMetricSpace γ]

/-- Take the key to be the short pair together with its radius band. -/
def Apart (I : Finset ι) (key : ι → α) (p : ι → γ) (r : ι → ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, key i = key j → i ≠ j → r i + r j < dist (p i) (p j)

theorem greedy (I : Finset ι) (key : ι → α) (p : ι → γ) (r : ι → ℝ)
    (pos : ∀ i ∈ I, 0 ≤ r i) :
    ∃ B ⊆ I, Apart B key p r ∧
        ∀ i ∈ I, ∃ j ∈ B, key j = key i ∧ r j ≤ r i ∧ dist (p j) (p i) ≤ 2*r i := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · subst I
      exact ⟨∅,Subset.rfl,by simp [Apart],by simp⟩
    obtain ⟨x,hx,m⟩ := exists_min_image I r h
    let B := I.filter fun i => key x = key i → r x+r i < dist (p x) (p i)
    have sub : B ⊆ I := filter_subset ..
    have out : x ∉ B := by
      intro hx'
      have z := (mem_filter.mp hx').2 rfl
      rw [dist_self] at z
      linarith only [z,pos x hx]
    have lt : B ⊂ I := ⟨sub,fun a => out (a hx)⟩
    obtain ⟨C,c,d,g⟩ := ih B lt fun i hi => pos i (sub hi)
    refine ⟨insert x C,insert_subset hx (c.trans sub),?_,?_⟩
    · intro i hi j hj eq ne
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact (ne rfl).elim
      · exact (mem_filter.mp (c b)).2 eq
      · rw [dist_comm,add_comm]
        exact (mem_filter.mp (c a)).2 eq.symm
      exact d i a j b eq ne
    intro i hi
    by_cases v : i ∈ B
    · obtain ⟨j,hj,t⟩ := g _ v
      exact ⟨j,mem_insert_of_mem hj,t⟩
    simp only [B,mem_filter,hi,true_and,not_forall,not_lt] at v
    obtain ⟨e,z⟩ := v
    exact ⟨x,mem_insert_self ..,e,m i hi,by linarith only [z,m i hi]⟩

/-- A bound for the representative families pays simultaneously for the
bands and for fixed centers even when the radii of the balls are unknown. -/
theorem records (I : Finset ι) (key : ι → α) (p : ι → γ) (r : ι → ℝ)
    (pos : ∀ i ∈ I, 0 ≤ r i) (M : ℕ)
    (pay : ∀ B ⊆ I, Apart B key p r → B.card ≤ M) :
    ∃ v : ι → γ, (∀ i ∈ I, dist (v i) (p i) ≤ 2*r i) ∧
      (I.image key).card ≤ M ∧ (I.image fun i => (key i, v i)).card ≤ M := by
  obtain ⟨B,h,d,g⟩ := greedy I key p r pos
  have some (i : ι) : ∃ j, i ∈ I → j ∈ B ∧ key j = key i ∧ dist (p j) (p i) ≤ 2*r i := by
    by_cases b : i ∈ I
    · obtain ⟨j,hj,e,_,t⟩ := g i b
      exact ⟨j,fun _ => ⟨hj,e,t⟩⟩
    exact ⟨i,fun a => (b a).elim⟩
  choose f hf using some
  have v := pay B h d
  refine ⟨p ∘ f,fun i hi => (hf i hi).2.2,?_,?_⟩
  · apply le_trans _ (card_image_le (s:=B) (f:=key) |>.trans v)
    apply card_le_card
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,(hf i hi).1,(hf i hi).2.1⟩
  apply le_trans _ (card_image_le (s:=B) (f:=fun i => (key i,p i)) |>.trans v)
  apply card_le_card
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨_,(hf i hi).1,Prod.ext (hf i hi).2.1 rfl⟩

end
end Voronoi.Views
