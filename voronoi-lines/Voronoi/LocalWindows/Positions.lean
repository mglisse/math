import Voronoi.RankWords.Rule

/-!
# Event ranks are monotone and strictly separate demands
-/

namespace Voronoi.LocalWindows

open Finset Timeline RankWords Endpoint
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [LinearOrder ι]
variable {A : γ → Finset ι} {E : Finset γ} {f : γ → α × α} {P : α → Finset ι}
variable {p q s : Finset ι} {t v : ι}
variable {i j k L b D N M C : ℕ} {z w : Word k} {Q : ℕ → Finset (Word k)}
variable {r u : Fin (k+1) → ι} {x : Fin L → ι}

def width (p : Finset ι) := if p = ∅ then 0 else 2+2*p.card

theorem width_size (p : Finset ι) : width p ≤ 4*p.card := by
  by_cases e : p = ∅
  · simp [width,e]
  have v := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  rw [width,if_neg e]
  omega

theorem increasing (p : Finset ι) : Monotone (position p) := by
  intro i j l
  rcases l.eq_or_lt with rfl|a
  · exact le_rfl
  have sub : p.filter (· ≤ i) ⊆ p.filter (· ≤ j) :=
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans a.le⟩
  have w := card_le_card sub
  by_cases q : j ∈ p
  · have d := card_lt_card (ssubset_iff_of_subset sub |>.mpr
      ⟨j,mem_filter.mpr ⟨q,le_rfl⟩,fun g => a.not_ge (mem_filter.mp g).2⟩)
    unfold position
    split_ifs <;> omega
  unfold position
  rw [if_neg q]
  split <;> omega

theorem inside (p : Finset ι) (t : ι) (ne : p ≠ ∅) : position p t < width p := by
  have := card_le_card (filter_subset (· ≤ t) p)
  unfold position
  rw [width,if_neg ne]
  split <;> omega

theorem used (a : Separated s p) (e : StrictMono x) (m : ∀ i, x i ∈ s)
    (l : 1 < L) : p ≠ ∅ := by
  obtain ⟨_,h,_⟩ := a _ (m ⟨0,by omega⟩) _ (m ⟨1,l⟩)
    (e (Fin.mk_lt_mk.mpr (by decide)))
  exact ne_empty_of_mem h

end
end Voronoi.LocalWindows
