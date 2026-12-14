import Voronoi.Anchors.Ranks

/-!
# Only one extra interval can straddle the boundary of a cell
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

open Voronoi.Orders.Space

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V W : ι → Finset E}
variable {f : Grid S} {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

def splitRow (f : Grid S) (V W : ι → Finset E) (t : ℕ) (z : E) (i : ι) :=
  ∃ x ∈ V i, ∀ y ∈ W i, ¬(f.point t x = z ↔ f.point t y = z)

/-- The representatives W are ordered. For any one cell, the contacts V
agree with them except possibly in one interval. -/
structure Rows (f : Grid S) (r : E → ℕ) (T : Finset ι) (V W : ι → Finset E) : Prop where
  reps : Intervals S r T W
  full : ∀ i ∈ T, (V i).Nonempty
  inside : ∀ i ∈ T, V i ⊆ S
  positive : ∀ i ∈ T, 0 < width (V i)
  one : ∀ t z, (T.filter (splitRow f V W t z)).card ≤ 1

theorem Rows.sub (v : Rows f r T V W) (s : U ⊆ T) : Rows f r U V W :=
  ⟨v.reps.sub s,fun _ h => v.full _ (s h),fun _ h => v.inside _ (s h),
    fun _ h => v.positive _ (s h),fun t z => (card_le_card
      (filter_subset_filter _ s)).trans (v.one t z)⟩

def allIn (f : Grid S) (T : Finset ι) (V : ι → Finset E) (t : ℕ) (z : E) :=
  T.filter fun i => ∀ x ∈ V i, f.point t x = z

def hitCell (f : Grid S) (T : Finset ι) (V : ι → Finset E) (t : ℕ) (z : E) :=
  T.filter fun i => ∃ x ∈ V i, f.point t x = z

theorem fringe (h : Ranks f 0 r) (v : Rows f r T V W) (t : ℕ) (z : E) :
    (hitCell f T V t z).card ≤ (allIn f T V t z).card + 3 := by
  let C := T.filter (splitRow f V W t z)
  let A := hitCell f T V t z \ C
  have good (i) (hi : i ∈ A) : i ∈ T ∧
      ∀ x ∈ V i, ∃ y ∈ W i, (f.point t x = z ↔ f.point t y = z) := by
    obtain ⟨m,e⟩ := mem_sdiff.mp hi
    have a := (mem_filter.mp m).1
    refine ⟨a,?_⟩
    intro x hx
    by_contra p
    exact e (mem_filter.mpr ⟨a,x,hx,fun y hy q => p ⟨y,hy,q⟩⟩)
  have pick (i) (hi : i ∈ A) : ∃ y ∈ W i, f.point t y = z := by
    obtain ⟨x,hx,p⟩ := (mem_filter.mp (mem_sdiff.mp hi).1).2
    obtain ⟨y,hy,b⟩ := (good _ hi).2 _ hx
    exact ⟨y,hy,b.mp p⟩
  suffices A.card ≤ (allIn f T V t z).card + 2 by
    have s : hitCell f T V t z ⊆ A ∪ C := by
      intro i hi
      by_cases m : i ∈ C
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,m⟩)
    have eq := Nat.add_le_add this (v.one t z)
    exact (card_le_card s).trans ((card_union_le _ _).trans eq)
  rcases A.eq_empty_or_nonempty with e|ne
  · rw [e]; simp
  let a := A.min' ne
  let b := A.max' ne
  have ha : a ∈ A := min'_mem _ _
  have hb : b ∈ A := max'_mem _ _
  obtain ⟨x,hx,l⟩ := pick _ ha
  obtain ⟨y,hy,u⟩ := pick _ hb
  have sub : A ⊆ insert a (insert b (allIn f T V t z)) := by
    intro i hi
    obtain ⟨m,e⟩ := good _ hi
    rcases (min'_le _ _ hi).eq_or_lt with q|q
    · exact mem_insert.mpr (.inl q.symm)
    refine mem_insert.mpr (.inr ?_)
    rcases (le_max' _ _ hi).eq_or_lt with p|p
    · exact mem_insert.mpr (.inl p)
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨m,fun w hw => ?_⟩))
    obtain ⟨s,hs,d⟩ := e _ hw
    have ma := (good _ ha).1
    have mb := (good _ hb).1
    have g := h.between t (Nat.zero_le _) x (v.reps.inside _ ma hx) s
      (v.reps.inside _ m hs) y (v.reps.inside _ mb hy) (v.reps.sorted _ ma _ m q _ hx _ hs).le
      (v.reps.sorted _ m _ mb p _ hs _ hy).le (l.trans u.symm)
    exact d.mpr (g.symm.trans l)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1))

end
end Voronoi.Anchors
