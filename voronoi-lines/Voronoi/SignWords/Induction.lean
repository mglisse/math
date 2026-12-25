import Voronoi.SignWords.Constant

/-!
# Adding the least exceptional height
-/

namespace Voronoi.SignWords

open Finset ThomCuts
open scoped Classical
noncomputable section

variable {ι : Type} {W U J : Finset ι} {C : Finset ℝ} {a : ℝ} {H : ι → ℝ}
variable {i j : ι} {m b n : ℕ} {P : ι → Prop}

theorem represent (p : Stable U H C P) (s : U ⊆ W)
    (same : ∀ i j, H i = H j → P i → P j) (w : C.card ≤ m) :
    ∃ J ∈ words W H m, ∀ i ∈ U, i ∈ J ↔ P i := by
  induction m generalizing C U with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero w)] at p
    exact p.constant s 0
  | succ m ih =>
    rcases C.eq_empty_or_nonempty with z|q
    · subst C
      exact p.constant s _
    let a := C.min' q
    have l : ∀ z ∈ C, a ≤ z := fun _ h => min'_le _ _ h
    have y : (C.erase a).card ≤ m := by
      rw [card_erase_of_mem (C.min'_mem q)]
      omega
    obtain ⟨R,g,t⟩ := ih (p.last a) ((filter_subset ..).trans s) y
    let c := decide (∃ i ∈ U, H i < a ∧ P i)
    let d := decide (∃ i ∈ U, H i = a ∧ P i)
    refine ⟨_,included (W:=W) (H:=H) (a:=a) (c:=c) (d:=d) g,?_⟩
    intro i u
    rcases lt_trichotomy (H i) a with x|x|x
    · rw [left (s u) x]
      simp only [c,decide_eq_true_eq]
      refine ⟨?_,fun h => ⟨i,u,x,h⟩⟩
      rintro ⟨j,v,b,h⟩
      exact p.first l v u b x h
    · rw [middle (s u) x]
      simp only [d,decide_eq_true_eq]
      refine ⟨?_,fun h => ⟨i,u,x,h⟩⟩
      rintro ⟨j,_,b,h⟩
      exact same j i (b.trans x.symm) h
    rw [right x]
    exact t i (mem_filter.mpr ⟨u,x⟩)

end
end Voronoi.SignWords
