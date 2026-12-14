import Voronoi.Exponent.Occupancy

/-!
# Width-prioritized clusters and their neighbors

Starting with a least-width record, remove all records at distance
at most a thousandth of its scale. The resulting centers are
separated, even when the scales vary by arbitrary factors.
-/

namespace Voronoi.Exponent.Grouping

open Finset
open scoped Classical

variable {ι E : Type*} [MetricSpace E] {A C T U : Finset ι} {x : ι → E}
variable {a s : ι → ℝ} {g : ι → ι} {m D : ℕ} {i j : ι}

structure Net (C T : Finset ι) (x : ι → E) (a s : ι → ℝ) (g : ι → ι) : Prop where
  center : T ⊆ C
  chosen : ∀ i ∈ C, g i ∈ T
  fixed : ∀ i ∈ T, g i = i
  minimal : ∀ i ∈ C, a (g i) ≤ a i
  close : ∀ i ∈ C, dist (x i) (x (g i)) ≤ s (g i)/1000
  sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → s i/2000 ≤ dist (x i) (x j)

/-- An auxiliary width dominating the original one. On such a family
we only need a bounded number of colors. -/
structure Spacing (C : Finset ι) (x : ι → E) (a s : ι → ℝ) : Prop where
  pos : ∀ i ∈ C, 0 < s i
  above : ∀ i ∈ C, a i ≤ s i
  lip : ∀ i ∈ C, ∀ j ∈ C, s i ≤ s j + dist (x i) (x j)
  overlap : ∀ ⦃i⦄, i ∈ C → ∀ ⦃j⦄, j ∈ C → dist (x i) (x j) ≤ s j/1000 →
    a j ≤ a i → dist (x i) (x j) ≤ 2*a i

theorem Spacing.centers (r : Spacing C x a s) (sub : U ⊆ C) :
    ∃ T g, Net U T x a s g := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|ne
    · subst U
      exact ⟨∅,id,by simp,by simp,by simp,by simp,by simp,by simp⟩
    obtain ⟨j,hj,best⟩ := exists_min_image U a ne
    have pos := r.pos j (sub hj)
    let V := U.filter fun i => s j/1000 < dist (x i) (x j)
    have vu : V ⊆ U := filter_subset _ _
    have out : j ∉ V := by simp [V,not_lt,le_of_lt (by positivity : 0 < s j/1000)]
    obtain ⟨T,g,t⟩ := ih V ⟨vu,fun uv => out (uv hj)⟩ (vu.trans sub)
    let f := fun i => if i ∈ V then g i else j
    refine ⟨insert j T,f,insert_subset hj (t.center.trans vu),?_,?_,?_,?_,?_⟩
    · intro i _
      unfold f
      split
      · next h => exact mem_insert_of_mem (t.chosen _ h)
      · exact mem_insert_self _ _
    · intro i hi
      rcases mem_insert.mp hi with rfl|v
      · exact if_neg out
      · exact (if_pos (t.center v)).trans (t.fixed _ v)
    · intro i hi
      unfold f
      split
      · next h => exact t.minimal _ h
      · exact best _ hi
    · intro i hi
      by_cases v : i ∈ V
      · simp only [f,if_pos v]
        exact t.close i v
      · simp only [f,if_neg v]
        exact le_of_not_gt fun h => v (mem_filter.mpr ⟨hi,h⟩)
    · intro i hi k hk d
      rcases mem_insert.mp hi with e|ti <;> rcases mem_insert.mp hk with f|tk
      · exact (d (e.trans f.symm)).elim
      · subst i
        rw [dist_comm]
        linarith only [pos,(mem_filter.mp (t.center tk)).2]
      · subst k
        linarith only [pos,(mem_filter.mp (t.center ti)).2,
          r.lip i (sub (vu (t.center ti))) j (sub hj)]
      · exact t.sep _ ti _ tk d

def Conflict (x : ι → E) (s : ι → ℝ) (i j : ι) :=
  dist (x i) (x j) < s i/2 ∨ dist (x i) (x j) < s j/2

theorem Conflict.symm (h : Conflict x s i j) : Conflict x s j i := by
  unfold Conflict at *
  rw [dist_comm]
  exact h.symm

theorem Conflict.local (e : Conflict x s i j) (r : Spacing C x a s)
    (hi : i ∈ C) (hj : j ∈ C) : s i/2 ≤ s j ∧ dist (x j) (x i) ≤ s i := by
  have v := r.lip _ hi _ hj
  have w := r.lip _ hj _ hi
  rw [dist_comm] at w ⊢
  rcases e with e|e <;> constructor <;> linarith only [v,w,e,show 0 ≤ dist (x i) (x j) from dist_nonneg]

theorem Net.neighbors (t : Net C T x a s g) (r : Spacing C x a s)
    (pack : Spatial.Packing E 4000 D) (hi : i ∈ T) :
    (T.filter (Conflict x s i)).card ≤ D*2 := by
  let U := T.filter (Conflict x s i)
  have hc := t.center hi
  have pos := r.pos _ hc
  have local' (j : ι) (hj : j ∈ U) : s i/2 ≤ s j ∧ dist (x j) (x i) ≤ s i :=
    (mem_filter.mp hj).2.local r hc (t.center (mem_filter.mp hj).1)
  have d {j k : ι} (hj : j ∈ U) (hk : k ∈ U) (ne : j ≠ k) :
      s i/4000 ≤ dist (x j) (x k) := by
    linarith only [(local' j hj).1,t.sep _ (mem_filter.mp hj).1 _ (mem_filter.mp hk).1 ne]
  have inj : Set.InjOn x (U : Set ι) := by
    intro j hj k hk eq
    by_contra ne
    have v := d hj hk ne
    rw [eq,dist_self] at v
    linarith
  change U.card ≤ _
  rw [← card_image_of_injOn inj]
  refine pack 2 (s i/4000) (by positivity) (x i) _ ?_ ?_
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    linarith only [(local' j hj).2]
  · intro W sub card
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (by omega : 1 < W.card)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hy)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (sub hz)
    linarith only [d hj hk (fun eq => ne (congrArg x eq)),Spatial.dist_le hy hz,pos]

end Voronoi.Exponent.Grouping
