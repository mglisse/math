import Voronoi.Exponent.GroupNet
import Mathlib.Data.Nat.Log

/-!
# Grouping lemma (23)

Counts split the given records into at most one more than log₂ M
bands. In each band the conflicts between centers have bounded
degree. A group belongs to one color and uses one actual record
as representative. The number of groups need not be bounded.
-/

namespace Voronoi.Exponent.Grouping

open Finset
open scoped Classical

variable {ι E β : Type*} [MetricSpace E] {A C T U : Finset ι} {x : ι → E}
variable {a s : ι → ℝ} {g : ι → ι} {m D H : ℕ} {i j : ι}

theorem color (G : ι → ι → Prop) (sym : ∀ i j, G i j → G j i)
    (degree : ∀ i ∈ T, (T.filter (G i)).card ≤ H) (sub : U ⊆ T) :
    ∃ c : ι → ℕ, (∀ i ∈ U, c i < H+1) ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → c i = c j → ¬G i j := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨c,b,good⟩ := ih ((subset_insert _ _).trans sub)
    have small : ((T.filter (G i)).image c).card < (range (H+1)).card := by
      rw [card_range]
      exact Nat.lt_succ_of_le (card_image_le.trans (degree _ (sub (mem_insert_self _ _))))
    obtain ⟨d,hd,unused⟩ := not_subset.mp (mt card_le_card small.not_ge)
    let f := fun j => if j = i then d else c j
    have old {j} (hj : j ∈ U) : f j = c j := if_neg (show j ≠ i from fun e => hi (e ▸ hj))
    have fresh {j} (hj : j ∈ U) (same : d = c j) (edge : G i j) : False :=
      unused (mem_image.mpr ⟨j,mem_filter.mpr ⟨sub (mem_insert_of_mem hj),edge⟩,same.symm⟩)
    refine ⟨f,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|v
      · simpa [f] using mem_range.mp hd
      · rw [old v]
        exact b j v
    · intro j hj k hk ne eq edge
      rcases mem_insert.mp hj with e|v <;> rcases mem_insert.mp hk with l|w
      · exact ne (e.trans l.symm)
      · subst j
        rw [old w,show f i = d by simp [f]] at eq
        exact fresh w eq edge
      · subst k
        rw [old v,show f i = d by simp [f]] at eq
        exact fresh v eq.symm (sym _ _ edge)
      · rw [old v,old w] at eq
        exact good _ v _ w ne eq edge

structure Groups (C : Finset ι) (x : ι → E) (a : ι → ℝ) (g : ι → ι) (c : ι → β) : Prop where
  mem : ∀ i ∈ C, g i ∈ C
  fixed : ∀ i ∈ C, g (g i) = g i
  same : ∀ i ∈ C, c (g i) = c i
  minimal : ∀ i ∈ C, a (g i) ≤ a i
  close : ∀ i ∈ C, dist (x i) (x (g i)) ≤ 2*a i
  apart : ∀ i ∈ C, ∀ j ∈ C, c i = c j → g i ≠ g j →
    a i ≤ 4*dist (x (g i)) (x (g j)) ∧
    100 * dist (x i) (x (g i)) ≤ dist (x (g i)) (x (g j))

theorem Spacing.group {s : ι → ℝ} (r : Spacing C x a s) (pack : Spatial.Packing E 4000 D) :
    ∃ (g : ι → ι) (c : ι → ℕ), (∀ i ∈ C, c i < D*2+1) ∧ Groups C x a g c := by
  obtain ⟨T,g,t⟩ := r.centers (Subset.refl C)
  obtain ⟨c,bnd,col⟩ := color (Conflict x s) (fun _ _ h => h.symm)
    (fun _ hi => t.neighbors r pack hi) (Subset.refl T)
  refine ⟨g,fun i => c (g i),fun _ hi => bnd _ (t.chosen _ hi),
    fun _ hi => t.center (t.chosen _ hi),fun _ hi => t.fixed _ (t.chosen _ hi),
    fun _ hi => congrArg c (t.fixed _ (t.chosen _ hi)),t.minimal,?_,?_⟩
  · intro i hi
    exact r.overlap hi (t.center (t.chosen _ hi)) (t.close i hi) (t.minimal i hi)
  · intro i hi j hj eq ne
    have sep : s (g i)/2 ≤ dist (x (g i)) (x (g j)) :=
      le_of_not_gt fun h => col _ (t.chosen _ hi) _ (t.chosen _ hj) ne eq (Or.inl h)
    have v := r.lip i hi (g i) (t.center (t.chosen _ hi))
    have w := t.close i hi
    constructor <;> linarith only [v,w,sep,r.above _ hi,dist_nonneg (x:=x i) (y:=x (g i))]


theorem Band.group (b : Band A C x a m) (pack : Spatial.Packing E 4000 D) :
    ∃ (g : ι → ι) (c : ι → ℕ), (∀ i ∈ C, c i < D*2+1) ∧ Groups C x a g c := by
  obtain ⟨s,r⟩ := b.scale
  have t : Spacing C x a s := ⟨fun i hi => (b.rad i hi).trans (r.above i hi),
    fun _ hi => (r.above _ hi).le,r.lip,fun _ hi _ hj => b.overlap r hi hj⟩
  exact t.group pack

theorem grouping (A : Finset ι) (x : ι → E) (pos : ∀ i ∈ A, 0 < a i)
    (pack : Spatial.Packing E 4000 D) :
    ∃ (g : ι → ι) (c : ι → ℕ × ℕ), Groups A x a g c ∧
      (A.image c).card ≤ (Nat.log 2 A.card + 1)*(D*2+1) := by
  let t (i : ι) := Nat.log 2 (hit A x i (a i)).card
  let C (k : ℕ) := A.filter fun i => t i = k
  have own (i) (hi : i ∈ A) : i ∈ C (t i) := mem_filter.mpr ⟨hi,rfl⟩
  have band (k : ℕ) : Band A (C k) x a (2^k) := by
    refine ⟨by positivity,fun i hi => pos _ (mem_filter.mp hi).1,?_,?_⟩
    · intro i hi
      obtain ⟨h,e⟩ := mem_filter.mp hi
      have p : 0 < (hit A x i (a i)).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨h,by rw [dist_self]; exact (pos _ h).le⟩⟩
      rw [← e]
      exact Nat.pow_log_le_self _ p.ne'
    · intro i hi
      rw [← (mem_filter.mp hi).2,Nat.mul_comm,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  choose f col b good using fun k => (band k).group pack
  let g (i : ι) := f (t i) i
  let c (i : ι) := (t i,col (t i) i)
  have hc (i) (hi : i ∈ A) : g i ∈ C (t i) := (good _).mem i (own i hi)
  have same (i) (hi : i ∈ A) : t (g i) = t i := (mem_filter.mp (hc i hi)).2
  refine ⟨g,c,⟨fun _ hi => (mem_filter.mp (hc _ hi)).1,?_,?_,
    fun i hi => (good _).minimal i (own i hi),fun i hi => (good _).close i (own i hi),?_⟩,?_⟩
  · intro i hi
    change f (t (g i)) (g i) = g i
    rw [same _ hi]
    exact (good _).fixed i (own _ hi)
  · intro i hi
    unfold c
    rw [same _ hi]
    exact Prod.ext rfl ((good _).same i (own i hi))
  · intro i hi j hj eq ne
    have e : t j = t i := congrArg Prod.fst eq.symm
    have v : j ∈ C (t i) := mem_filter.mpr ⟨hj,e⟩
    simp only [c,g,Prod.mk.injEq,e] at eq ne ⊢
    exact (good _).apart i (own i hi) j v eq.2 ne
  · let U := range (Nat.log 2 A.card + 1) ×ˢ range (D*2+1)
    have sub : A.image c ⊆ U := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
        mem_range.mpr (b _ _ (own i hi))⟩
      change Nat.log 2 (hit A x i (a i)).card ≤ Nat.log 2 A.card
      apply Nat.log_mono_right
      unfold hit
      exact card_filter_le _ _
    exact (card_le_card sub).trans (by simp [U])

theorem uniform (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] :
    ∃ B : ℕ, ∀ (A : Finset ι) (x : ι → F) (a : ι → ℝ), (∀ i ∈ A, 0 < a i) →
      ∃ (g : ι → ι) (c : ι → ℕ × ℕ), Groups A x a g c ∧
        (A.image c).card ≤ (Nat.log 2 A.card + 1)*B := by
  obtain ⟨D,p⟩ := Spatial.packing F 4000
  exact ⟨D*2+1,fun A x _ pos => grouping A x pos p⟩

end Voronoi.Exponent.Grouping
