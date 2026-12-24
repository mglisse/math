import Voronoi.Orders.Count

/-!
# Hitting the intervals of a pair by disjoint visits
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

/-- The selected closed intervals do not overlap. -/
def Apart (a : ι → ι) (V : Finset ι) : Prop :=
  ∀ ⦃i⦄, i ∈ V → ∀ ⦃j⦄, j ∈ V → i < j → i < a j

def Meets (a : ι → ι) (V : Finset ι) (i : ι) : Prop :=
  ∃ t ∈ V, a i ≤ t ∧ t ≤ i

omit [Fintype ι] in
theorem choose_visits (low : ∀ i, a i ≤ i) (U : Finset ι) :
    ∃ V ⊆ U, Apart a V ∧ ∀ i ∈ U, Meets a V i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,Subset.rfl,by simp [Apart],by simp⟩
    let i := U.min' ne
    have mi : i ∈ U := min'_mem _ _
    let W := U.filter fun j => i < a j
    have sub : W ⊆ U := filter_subset _ _
    have lt : W ⊂ U := ssubset_iff_of_subset sub |>.mpr
      ⟨i,mi,fun h => (low i).not_gt (mem_filter.mp h).2⟩
    obtain ⟨V,s,apart,hit⟩ := ih W lt
    refine ⟨insert i V,insert_subset mi (s.trans sub),?_,?_⟩
    · intro t mt u mu h
      rcases mem_insert.mp mu with rfl|v
      · exact (h.not_ge (min'_le _ _ (insert_subset mi (s.trans sub) mt))).elim
      rcases mem_insert.mp mt with rfl|p
      · exact (mem_filter.mp (s v)).2
      exact apart p v h
    intro j mj
    rcases le_or_gt (a j) i with p|p
    · exact ⟨i,mem_insert_self _ _,p,min'_le _ _ mj⟩
    obtain ⟨t,mt,q⟩ := hit j (mem_filter.mpr ⟨mj,p⟩)
    exact ⟨t,mem_insert_of_mem mt,q⟩

/-- Only selected right endpoints will be used in the ordinary interval cover. -/
structure Visits (g : ι → Finset α) (a : ι → ι) (B : α × α → Finset ι) : Prop where
  low : ∀ i, a i ≤ i
  actual : ∀ ⦃e i⦄, i ∈ B e → e ∈ two (g i)
  apart : ∀ e, Apart a (B e)
  hit : ∀ ⦃e i⦄, e ∈ two (g i) → Meets a (B e) i

omit [Fintype α] in
theorem visits (g : ι → Finset α) (low : ∀ i, a i ≤ i) :
    ∃ B, Visits g a B := by
  choose B sub apart h using fun e : α × α =>
    choose_visits low (univ.filter fun i => e ∈ two (g i))
  exact ⟨B,low,fun e _ p => (mem_filter.mp (sub e p)).2,apart,
    fun e _ p => h e _ (mem_filter.mpr ⟨mem_univ _,p⟩)⟩

omit [Fintype ι] in
theorem Visits.small (v : Visits g a B) (size : ∀ i, (g i).card ≤ 4) : Small B := by
  intro x t
  refine (card_le_card ?_).trans (size t)
  intro y m
  rcases (mem_filter.mp m).2 with p|p
  · exact (mem_two.mp (v.actual p)).2.1
  exact (mem_two.mp (v.actual p)).1

end
end Voronoi.Spans
