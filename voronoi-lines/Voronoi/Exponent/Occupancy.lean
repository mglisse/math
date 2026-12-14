import Voronoi.Exponent.Packing

/-!
# Grouping marks of different widths by local counts

Records are counted with multiplicity at repeated positions. For a
fixed count band m ≤ count < 2m, take the distance to the 2m-th
record in the whole set. This varies with Lipschitz constant one.
-/

namespace Voronoi.Exponent.Grouping

open Finset
open scoped Classical

variable {ι E : Type*} [MetricSpace E] {A C : Finset ι} {x : ι → E}
variable {a s : ι → ℝ} {i j : ι} {m : ℕ}

noncomputable def hit (A : Finset ι) (x : ι → E) (i : ι) (r : ℝ) :=
  A.filter fun j => dist (x j) (x i) ≤ r

noncomputable def near (A : Finset ι) (x : ι → E) (i : ι) (r : ℝ) :=
  A.filter fun j => dist (x j) (x i) < r

structure Band (A C : Finset ι) (x : ι → E) (a : ι → ℝ) (m : ℕ) : Prop where
  pos : 0 < m
  rad : ∀ i ∈ C, 0 < a i
  low : ∀ i ∈ C, m ≤ (hit A x i (a i)).card
  high : ∀ i ∈ C, (hit A x i (a i)).card < 2*m

structure Scale (A C : Finset ι) (x : ι → E) (a s : ι → ℝ) (m : ℕ) : Prop where
  above : ∀ i ∈ C, a i < s i
  few : ∀ i ∈ C, (near A x i (s i)).card < 2*m
  lip : ∀ i ∈ C, ∀ j ∈ C, s i ≤ s j + dist (x i) (x j)

structure Threshold (A : Finset ι) (x : ι → E) (m : ℕ) (i : ι) (s : ℝ) : Prop where
  enough : m ≤ (hit A x i s).card
  first : ∀ r, m ≤ (hit A x i r).card → s ≤ r

theorem threshold (x : ι → E) (i : ι) (pm : 0 < m) (large : m ≤ A.card) :
    ∃ r : ℝ, Threshold A x m i r := by
  let f (j : ι) := dist (x j) (x i)
  let T := A.filter fun j => m ≤ (hit A x i (f j)).card
  have ne : T.Nonempty := by
    obtain ⟨j,hj,b⟩ := exists_max_image A f (card_pos.mp (pm.trans_le large))
    have sub : A ⊆ hit A x i (f j) := fun y hy => mem_filter.mpr ⟨hy,b y hy⟩
    exact ⟨j,mem_filter.mpr ⟨hj,large.trans (card_le_card sub)⟩⟩
  obtain ⟨j,hj,b⟩ := exists_min_image T f ne
  refine ⟨f j,(mem_filter.mp hj).2,?_⟩
  intro r size
  obtain ⟨k,hk,c⟩ := exists_max_image _ f (card_pos.mp (pm.trans_le size))
  have sub : hit A x i r ⊆ hit A x i (f k) :=
    fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,c y hy⟩
  exact (b k (mem_filter.mpr ⟨(mem_filter.mp hk).1,
    size.trans (card_le_card sub)⟩)).trans (mem_filter.mp hk).2

theorem Threshold.few {r : ℝ} (t : Threshold A x m i r) (pm : 0 < m) :
    (near A x i r).card < m := by
  by_contra! h
  obtain ⟨j,hj,b⟩ := exists_max_image _ (fun j => dist (x j) (x i)) (card_pos.mp (pm.trans_le h))
  have sub : near A x i r ⊆ hit A x i (dist (x j) (x i)) :=
    fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,b y hy⟩
  exact (mem_filter.mp hj).2.not_ge (t.first _ (h.trans (card_le_card sub)))

theorem Threshold.lip {r t : ℝ} (u : Threshold A x m i r) (v : Threshold A x m j t) :
    r ≤ t+dist (x i) (x j) := by
  refine u.first _ (v.enough.trans (card_le_card ?_))
  intro y hy
  obtain ⟨mem,h⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem,(dist_triangle_right _ _ _).trans (add_le_add_left h _)⟩

theorem Band.scale (b : Band A C x a m) : ∃ s, Scale A C x a s m := by
  rcases le_or_gt (2*m) A.card with large|small
  · have pm : 0 < 2*m := Nat.mul_pos (by decide) b.pos
    choose s cut using fun i => threshold x i pm large
    refine ⟨s,?_,fun i _ => (cut i).few pm,fun i _ j _ => (cut i).lip (cut j)⟩
    intro i hi
    by_contra! h
    have sub : hit A x i (s i) ⊆ hit A x i (a i) := by
      intro y hy
      obtain ⟨e,g⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨e,g.trans h⟩
    exact (b.high i hi).not_ge ((cut i).enough.trans (card_le_card sub))
  · have c : ∃ r, ∀ i ∈ C, a i < r := by
      rcases C.eq_empty_or_nonempty with e|ne
      · exact ⟨0,by simp [e]⟩
      obtain ⟨i,_,top⟩ := exists_max_image C a ne
      exact ⟨a i+1,fun j hj => (top j hj).trans_lt (by linarith)⟩
    obtain ⟨r,g⟩ := c
    exact ⟨fun _ => r,g,fun i _ => (card_filter_le _ _).trans_lt small,
      fun i _ j _ => le_add_of_nonneg_right dist_nonneg⟩

theorem Band.overlap (b : Band A C x a m) (r : Scale A C x a s m)
    (hi : i ∈ C) (hj : j ∈ C)
    (close : dist (x i) (x j) ≤ s j/1000) (smaller : a j ≤ a i) :
    dist (x i) (x j) ≤ 2*a i := by
  by_cases direct : s j/1000 ≤ 2*a i
  · exact close.trans direct
  have p := b.rad _ hi
  have sub : hit A x i (a i) ∪ hit A x j (a j) ⊆ near A x j (s j) := by
    intro y hy
    rcases mem_union.mp hy with v|v
    · obtain ⟨mem,d⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨mem,by linarith only [dist_triangle (x y) (x i) (x j),close,d,direct,p]⟩
    · obtain ⟨mem,d⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨mem,d.trans_lt (r.above j hj)⟩
  have tooFew := (card_le_card sub).trans_lt (r.few _ hj)
  have both : 0 < (hit A x i (a i) ∩ hit A x j (a j)).card := by
    have h := card_union_add_card_inter (hit A x i (a i)) (hit A x j (a j))
    have d := b.low _ hi
    have e := b.low _ hj
    omega
  obtain ⟨y,h⟩ := card_pos.mp both
  obtain ⟨v,w⟩ := mem_inter.mp h
  linarith only [dist_triangle_left (x i) (x j) (x y),smaller,(mem_filter.mp v).2,(mem_filter.mp w).2]

end Voronoi.Exponent.Grouping
