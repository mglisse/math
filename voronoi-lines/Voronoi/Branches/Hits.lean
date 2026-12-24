import Voronoi.Branches.Reading

/-!
# A deepest top hits all remaining paths meeting its path
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

/-- No two selected marks share a node on their paths. -/
def Apart (p q : ι → γ) (V : Finset ι) :=
  ∀ ⦃i⦄, i ∈ V → ∀ ⦃j⦄, j ∈ V → ∀ a, p i ≤ a → a ≤ q i → p j ≤ a → a ≤ q j → i = j

omit [Fintype γ] [Fintype ι] in
theorem choose_visits (τ : Tree γ F) (low : ∀ i, p i ≤ q i) (U : Finset ι) :
    ∃ V ⊆ U, Apart p q V ∧ ∀ i ∈ U, ∃ j ∈ V, p i ≤ p j ∧ p j ≤ q i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,Subset.rfl,by simp [Apart],by simp⟩
    obtain ⟨_,m,h⟩ := exists_maximal (ne.image p)
    obtain ⟨i,mi,rfl⟩ := mem_image.mp m
    let W := U.filter fun j => ¬(p j ≤ p i ∧ p i ≤ q j)
    have sub : W ⊆ U := filter_subset _ _
    have lt : W ⊂ U := ssubset_iff_of_subset sub |>.mpr
      ⟨i,mi,fun r => (mem_filter.mp r).2 ⟨le_rfl,low _⟩⟩
    have away (j) (m : j ∈ W) (a : γ) (x : p i ≤ a) (l : p j ≤ a) (r : a ≤ q j) :
        False := by
      have b : p j ≤ p i := (τ.chain l x).elim id (h (mem_image_of_mem p (sub m)))
      exact (mem_filter.mp m).2 ⟨b,x.trans r⟩
    obtain ⟨V,s,apart,hit⟩ := ih W lt
    refine ⟨insert i V,insert_subset mi (s.trans sub),?_,?_⟩
    · intro t mt u mu a l r x y
      rcases mem_insert.mp mt with rfl|d
      · rcases mem_insert.mp mu with rfl|e
        · rfl
        exact (away _ (s e) _ l x y).elim
      rcases mem_insert.mp mu with rfl|e
      · exact (away _ (s d) _ x l r).elim
      exact apart d e a l r x y
    intro j mj
    by_cases b : p j ≤ p i ∧ p i ≤ q j
    · exact ⟨i,mem_insert_self _ _,b⟩
    obtain ⟨t,mt,k⟩ := hit j (mem_filter.mpr ⟨mj,b⟩)
    exact ⟨t,mem_insert_of_mem mt,k⟩

omit [Fintype γ] [Fintype ι] in
theorem Apart.pay (z : Apart p q V) (m : ∀ i ∈ V, Meets p q A i) : V.card ≤ A.card := by
  rcases V.eq_empty_or_nonempty with rfl|⟨t,_⟩
  · simp
  letI : Nonempty γ := ⟨p t⟩
  choose! f h l r using m
  refine card_le_card_of_injOn f (fun i a => h i a) ?_
  intro i mi j mj e
  exact z mi mj (f i) (l i mi) (r i mi) (e.symm ▸ l j mj) (e.symm ▸ r j mj)

end
end Voronoi.Branches
