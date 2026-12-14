import Voronoi.Exponent.LineSweep

/-!
# From common intervals of foot norms to disjoint paths

The sole component hypothesis labels the strict two-site winning
regions on the bounded graph with at most N codes so that equal
codes can be joined. The codes can be arbitrary on infeasible points.
All threshold levels in this file are squared radii.
-/

namespace Voronoi.Exponent.LiftedSlice

open Finset Nearest
open scoped Classical

variable {α E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LinearOrder ι]
variable {A : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {s : α → Bool} {N : ℕ} {T : Finset ι} {i j : α}
variable {a b : ι → ℝ} {W : ι → α → α → E}

def Components (A : α → Site E) (V : Finset α) (s : α → Bool) (N : ℕ) : Prop :=
  ∃ tag : α → α → E → Fin N, ∀ i ∈ V, ∀ j ∈ V, ∀ X Y,
    Win A V s i j X → Win A V s i j Y → tag i j X = tag i j Y →
    JoinedIn {Z | Win A V s i j Z} X Y

structure Steps (G : α → α → Prop) (A : α → Site E) (V : Finset α) (s : α → Bool)
    (T : Finset ι) (a b : ι → ℝ) (W : ι → α → α → E) : Prop where
  ordered : ∀ t ∈ T, ∀ u ∈ T, t < u → b t < a u
  win : ∀ i ∈ V, ∀ j ∈ V, G i j → ∀ t ∈ T, Win A V s i j (W t i j)
  bounds : ∀ i ∈ V, ∀ j ∈ V, G i j → ∀ t ∈ T, ∀ k, k = i ∨ k = j →
    ‖(A k).foot (W t i j)‖^2 ∈ Set.Icc (a t) (b t)

/-- Ignore the final step and at most N - 1 other last occurrences for
each coordinate. At some remaining step, every coordinate occurs again,
possibly at a different later step for each coordinate. -/
theorem simultaneous_return {β : Type*} [Fintype β] (tag : β → ι → Fin N)
    (many : Fintype.card β * (N-1) + 1 < T.card) :
    ∃ t ∈ T, ∀ k, ∃ u ∈ T, t < u ∧ tag k t = tag k u := by
  have ne : T.Nonempty := card_pos.mp (by omega)
  let r := T.max' ne
  have hr : r ∈ T := T.max'_mem ne
  let last (k : β) := T.filter fun t => ∀ u ∈ T, t < u → tag k t ≠ tag k u
  have bound (k : β) : (last k).card ≤ N := by
    have inj : Set.InjOn (tag k) (last k : Set ι) := by
      intro t ht u hu e
      obtain ⟨a,b⟩ := mem_filter.mp ht
      obtain ⟨v,w⟩ := mem_filter.mp hu
      exact le_antisymm (le_of_not_gt fun q => w t a q e.symm)
        (le_of_not_gt fun q => b u v q e)
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have size (k : β) (_ : k ∈ univ) : ((last k).erase r).card ≤ N - 1 := by
    have m : r ∈ last k := mem_filter.mpr ⟨hr,fun u hu l => False.elim
      ((T.le_max' u hu).not_gt l)⟩
    rw [card_erase_of_mem m]
    exact Nat.sub_le_sub_right (bound k) _
  have union := Storage.union_card_le univ (fun k => (last k).erase r) size
  rw [card_univ] at union
  have miss : ¬ T.erase r ⊆ univ.biUnion (fun k => (last k).erase r) := by
    intro sub
    have h := (card_le_card sub).trans union
    rw [card_erase_of_mem hr] at h
    omega
  obtain ⟨t,mt,free⟩ := not_subset.mp miss
  obtain ⟨nr,ht⟩ := mem_erase.mp mt
  refine ⟨t,ht,fun k => ?_⟩
  by_contra! h
  exact free (mem_biUnion.mpr ⟨k,mem_univ _,mem_erase.mpr
    ⟨nr,mem_filter.mpr ⟨ht,h⟩⟩⟩)

theorem extraction (c : Components A V s N) (steps : Steps G A V s T a b W)
    (many : V.card*V.card*(N-1)+1 < T.card) :
    ∃ t ∈ T, ∀ i ∈ V, ∀ j ∈ V, G i j → ∃ u ∈ T, t < u ∧
      JoinedIn {Z | Win A V s i j Z} (W t i j) (W u i j) := by
  obtain ⟨tag,h⟩ := c
  let code := fun (p : V × V) (t : ι) => tag p.1 p.2 (W t p.1 p.2)
  obtain ⟨t,ht,f⟩ := simultaneous_return (T:=T) code (by simpa using many)
  refine ⟨t,ht,?_⟩
  intro i hi j hj g
  obtain ⟨u,hu,lt,e⟩ := f (⟨i,hi⟩,⟨j,hj⟩)
  exact ⟨u,hu,lt,h i hi j hj _ _ (steps.win _ hi _ hj g t ht) (steps.win _ hi _ hj g u hu) e⟩

theorem empty_graph (none : ∀ i ∈ V, ∀ j ∈ V, G i j → False) :
    Nonempty (Plane.GraphImage G V ℂ) :=
  ⟨fun _ => 0,fun _ _ => ∅,fun _ hi _ hj e => (none _ hi _ hj e).elim,
    fun _ hi _ hj e => (none _ hi _ hj e).elim⟩

theorem Steps.plane (v : Steps G A V s T a b W) (f : Frame E) (sk : Skew A)
    (c : Components A V s N) (many : V.card*V.card*(N-1)+1 < T.card) :
    Nonempty (Plane.GraphImage G V ℂ) := by
  by_cases some : ∃ i ∈ V, ∃ j ∈ V, G i j
  · obtain ⟨i,hi,j,hj,g⟩ := some
    obtain ⟨t,ht,next⟩ := extraction c v many
    obtain ⟨u,hu,lt,_⟩ := next i hi j hj g
    obtain ⟨r,m,low⟩ := exists_min_image (T.filter fun x => t < x) a
      ⟨u,mem_filter.mpr ⟨hu,lt⟩⟩
    obtain ⟨hr,tr⟩ := mem_filter.mp m
    obtain ⟨L,lo,top⟩ := exists_between (v.ordered t ht r hr tr)
    have small : ‖(A i).p‖^2 < L := by
      have low := (v.bounds _ hi _ hj g t ht _ (.inl rfl)).2.trans_lt lo
      rw [Site.foot,Site.station_norm] at low
      linarith only [low,sq_nonneg ((A i).station (W t i j))]
    refine line_plane f sk ⟨i,hi,small⟩ (s:=s) ?_
    intro x hx y hy e
    obtain ⟨z,hz,tz,path⟩ := next x hx y hy e
    have up := top.trans_le (low z (mem_filter.mpr ⟨hz,tz⟩))
    exact ⟨_,_,path,
      ⟨(v.bounds _ hx _ hy e t ht _ (.inl rfl)).2.trans_lt lo,
       (v.bounds _ hx _ hy e t ht _ (.inr rfl)).2.trans_lt lo⟩,
      up.trans_le (v.bounds _ hx _ hy e z hz _ (.inl rfl)).1,
      up.trans_le (v.bounds _ hx _ hy e z hz _ (.inr rfl)).1⟩
  · exact empty_graph (fun i hi j hj g => some ⟨i,hi,j,hj,g⟩)

theorem excluded [DecidableEq α] {q : ℕ} (f : Frame E) (sk : Skew A) (simp : Layers.Simple G)
    (c : ∀ S ⊆ V, S.card ≤ 9*q+6 → Components A S s N)
    (many : (9*q+6)*(9*q+6)*(N-1)+1 < T.card)
    (v : ∀ S ⊆ V, S.card ≤ 9*q+6 → Steps G A S s T a b W) :
    ¬ Layers.Model G V q := by
  apply Plane.GraphImage.excluded simp
  intro S sub size
  exact (v S sub size).plane f sk (c S sub size)
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul size size)) 1).trans_lt many)

end Voronoi.Exponent.LiftedSlice
