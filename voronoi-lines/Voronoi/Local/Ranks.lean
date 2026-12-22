import Voronoi.Paths.Levels

/-!
# Disjoint intervals along a path in a tree of cells
-/

namespace Voronoi.Local

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {A : Finset α} {i j k l u v z : α} {x y : β}
variable {d t : α → ℝ} {C : α → Finset β} {r : α → ℕ} {a b n : ℕ}

def Above (d t : α → ℝ) (C : α → Finset β) (i j : α) : Prop :=
  t i ≤ d j ∧ C i ⊆ C j

structure Ranks (A : Finset α) (d t : α → ℝ) (C : α → Finset β) (r : α → ℕ) : Prop where
  rise : ∀ i ∈ A, ∀ j ∈ A, Above d t C i j → r j < r i
  next : ∀ i ∈ A, 0 < r i → ∃ j ∈ A, Above d t C i j ∧ r i = r j+1

/-- Count a longest sequence of ancestors whose intervals start after
the previous interval has ended. The count excludes the mark itself. -/
theorem ranks (C : α → Finset β) (short : ∀ i ∈ A, d i < t i) :
    ∃ r, Ranks A d t C r := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|u
    · exact ⟨fun _ => 0,by constructor <;> simp⟩
    obtain ⟨x,hx,low⟩ := exists_min_image A d u
    obtain ⟨r,h⟩ := ih _ (erase_ssubset hx) (fun _ m => short _ (mem_erase.mp m).2)
    let B := A.filter (Above d t C x)
    have ne (i) (mi : i ∈ A) (q : Above d t C x i) : i ≠ x := by
      rintro rfl
      exact (short _ mi).not_ge q.1
    let l := B.sup fun i => r i+1
    let s (i) := if i = x then l else r i
    have old {i} (m : i ∈ A.erase x) : s i = r i := if_neg (mem_erase.mp m).1
    refine ⟨s,?_,?_⟩
    · intro i mi j mj e
      have g : j ≠ x := by
        rintro rfl
        exact (short _ mi).not_ge (e.1.trans (low _ mi))
      rw [old (mem_erase.mpr ⟨g,mj⟩)]
      by_cases a : i = x
      · subst i
        rw [show s x = l from if_pos rfl]
        exact le_sup (f:=fun i => r i+1) (mem_filter.mpr ⟨mj,e⟩ : j ∈ B)
      rw [old (mem_erase.mpr ⟨a,mi⟩)]
      exact h.rise _ (mem_erase.mpr ⟨a,mi⟩) _ (mem_erase.mpr ⟨g,mj⟩) e
    intro i mi p
    by_cases a : i = x
    · subst i
      rw [show s x = l from if_pos rfl] at p ⊢
      have z : B.Nonempty := by
        by_contra! deny
        simp [l,deny] at p
      obtain ⟨k,m,v⟩ := exists_max_image B (fun i => r i+1) z
      obtain ⟨a,f⟩ := mem_filter.mp m
      refine ⟨k,a,f,?_⟩
      rw [old (mem_erase.mpr ⟨ne _ a f,a⟩)]
      exact le_antisymm (Finset.sup_le v) (le_sup (f:=fun i => r i+1) m)
    have g : i ∈ A.erase x := mem_erase.mpr ⟨a,mi⟩
    rw [old g] at p ⊢
    obtain ⟨k,m,f,e⟩ := h.next _ g p
    exact ⟨k,(mem_erase.mp m).2,f,by rw [old m,e]⟩

end
end Voronoi.Local
