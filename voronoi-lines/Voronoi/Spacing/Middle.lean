import Voronoi.Spacing.Bins

/-!
# Keeping only whole intervals inside the selected bin
-/

namespace Voronoi.Spacing

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] {T U W : Finset ι}
variable {V : ι → Finset ℝ} {a b k n m h : ℕ} {K R L H w x y z : ℝ} {i j : ι}

structure Ordered (T : Finset ι) (V : ι → Finset ℝ) : Prop where
  full : ∀ i ∈ T, (V i).Nonempty
  step : ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y

theorem Ordered.sub (q : Ordered T V) (s : U ⊆ T) : Ordered U V :=
  ⟨fun _ h => q.full _ (s h),fun _ h _ g => q.step (s h) (s g)⟩

theorem keep (D : Finset ι) (i : ι) : D.card ≤ (D.erase i).card + 1 := by
  by_cases a : i ∈ D
  · rw [card_erase_of_mem a]
    omega
  rw [erase_eq_of_notMem a]
  omega

theorem fit (q : Ordered U V) (p : 0 < w) (g : H-L = 2*K*w)
    (u : ∀ i ∈ U, ∀ x ∈ V i, L ≤ x ∧ x ≤ H)
    (b : bins K*(m+1) < U.card) :
    ∃ W ⊆ U, m ≤ W.card ∧ width (W.biUnion V) ≤ w := by
  choose! f a using q.full
  obtain ⟨D,s,r,t⟩ := part (fun i => index L w (f i))
    (fun i z => number p (u _ z _ (a _ z)).2 g) b
  let l := D.min' (card_pos.mp (by omega))
  let j := D.max' (card_pos.mp (by omega))
  have ml : l ∈ D := min'_mem ..
  have mj : j ∈ D := max'_mem ..
  let W := (D.erase l).erase j
  have inside : W ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have covers (x : ℝ) (z : x ∈ W.biUnion V) : f l ≤ x ∧ x ≤ f j := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp z
    have ij := (mem_erase.mp hi).1
    have il := (mem_erase.mp (mem_erase.mp hi).2).1
    refine ⟨(q.step (s ml) (s (inside hi)) ?_ _ (a _ (s ml)) x hx).le,
      (q.step (s (inside hi)) (s mj) ?_ x hx _ (a _ (s mj))).le⟩
    · exact lt_of_le_of_ne (D.min'_le _ (inside hi)) (Ne.symm il)
    exact lt_of_le_of_ne (D.le_max' _ (inside hi)) ij
  have d := close p (u _ (s ml) _ (a _ (s ml))).1 (t _ ml _ mj)
  refine ⟨W,inside.trans s,?_,width_le p.le ?_⟩
  · have := keep D l
    have := keep (D.erase l) j
    unfold W
    omega
  intro x hx y hy
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr (by constructor <;> linarith only [d,(covers x hx).1,
    (covers x hx).2,(covers y hy).1,(covers y hy).2])

end
end Voronoi.Spacing
