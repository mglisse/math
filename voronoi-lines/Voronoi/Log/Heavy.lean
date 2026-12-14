import Voronoi.Log.Nets

/-!
# Halving a set using one heavy cell
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Spatial
variable {E : Type} [MetricSpace E] {S U V A : Finset E} {x y : E}
variable {K a : ℝ} {D B L : ℕ}

namespace NetTree

variable (f : NetTree S) {t : ℕ}

/-- Only a bounded number of centers at any one level can lie near x. -/
theorem local_count (pack : Packing E K D) (A : Finset E) (x : E)
    (sub : A ⊆ S.image (f.point t)) (close : ∀ y ∈ A, dist y x ≤ K*f.scale t) :
    A.card ≤ D*2 := by
  refine pack 2 _ (f.pos t) x A close ?_
  intro T inc card
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (sub (inc hy))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (sub (inc hz))
  linarith only [f.apart t u hu v hv ne,dist_le hy hz,nonneg T]

noncomputable def cell (U : Finset E) (t : ℕ) (z : E) :=
  U.filter fun x => f.point t x = z

theorem mem {z : E} : x ∈ f.cell U t z ↔ x ∈ U ∧ f.point t x = z := mem_filter

theorem small (sub : U ⊆ S) (z : E) : width (f.cell U t z) ≤ 4*f.scale t := by
  refine width_le (by have := f.pos t; positivity) ?_
  intro x hx y hy
  obtain ⟨h,e⟩ := f.mem.mp hx
  obtain ⟨g,b⟩ := f.mem.mp hy
  have a := f.near t x (sub h)
  rw [e,← b] at a
  linarith only [a,f.near t y (sub g),dist_triangle_left x y (f.point t y)]

/-- Use the first level at which some cell has more than half
of U. All the cells one level finer have size at most half. -/
theorem heavy (sub : U ⊆ S) (big : 1 < U.card) :
    ∃ t z, U.card < (f.cell U (t+1) z).card*2 ∧
      ∀ w, (f.cell U t w).card*2 ≤ U.card := by
  let P (t : ℕ) := ∃ z, U.card < (f.cell U t z).card*2
  have somewhere : ∃ t, P t := by
    obtain ⟨t,together⟩ := f.root
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
    have all : f.cell U t (f.point t x) = U :=
      filter_true_of_mem (fun y hy => together y (sub hy) x (sub hx))
    exact ⟨t,_,by rw [all]; omega⟩
  have pos : 0 < Nat.find somewhere := by
    by_contra! h
    obtain ⟨z,hz⟩ := Nat.find_spec somewhere
    rw [show Nat.find somewhere = 0 by omega] at hz
    have le : (f.cell U 0 z).card ≤ 1 := by
      apply card_le_one.mpr
      exact fun _ h _ g => by simpa only [f.first] using (f.mem.mp h).2.trans (f.mem.mp g).2.symm
    omega
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨z,hz⟩ := Nat.find_spec somewhere
  rw [e] at hz
  exact ⟨t,z,hz,fun w => le_of_not_gt (fun h => Nat.find_min somewhere (by omega : t < _)
    ⟨w,h⟩)⟩

theorem children {z : E} (pack : Packing E 6 D) (sub : U ⊆ S) :
    ((f.cell U (t+1) z).image (f.point t)).card ≤ D*2 := by
  refine f.local_count pack _ z (t:=t) (image_mono _ (Subset.trans (filter_subset _ _) sub)) ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨m,e⟩ := f.mem.mp hx
  rw [← e]
  linarith only [dist_triangle_right (f.point t x) (f.point (t+1) x) x,f.double t,
    f.near t x (sub m),f.near (t+1) x (sub m)]

def Regular (U : Finset E) (F : Finset (Finset E)) :=
  ∃ T, ∀ V ∈ F, V ≠ T → 1 < V.card → ∃ t z, V = f.cell U t z

/-- All but at most one part are cells in the original nested partitions.
Every nonsingleton part has at most half the points of the parent. -/
theorem split (pack : Packing E 6 D) (sub : U ⊆ S) :
    ∃ F, Division U F (D*2+1) 2 ∧ f.Regular U F := by
  by_cases big : 1 < U.card
  case neg =>
    refine ⟨_,single_division (by omega) _,∅,?_⟩
    intro V hv _ g
    obtain ⟨x,_,rfl⟩ := mem_singles.mp hv
    simp at g
  obtain ⟨t,z,wide,narrow⟩ := f.heavy sub big
  let W := f.cell U (t+1) z
  let T := U \ W
  let R := W.image (f.point t)
  let F := R.image (f.cell U t)
  have main (V) (hv : V ∈ F) : V ⊆ W ∧ V.Nonempty ∧ ∃ y, V = f.cell U t y := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine ⟨?_,⟨x,f.mem.mpr ⟨(f.mem.mp hx).1,rfl⟩⟩,_,rfl⟩
    intro y m
    obtain ⟨u,e⟩ := f.mem.mp m
    exact f.mem.mpr ⟨u,(f.next _ _ _ e).trans (f.mem.mp hx).2⟩
  have wu : W ⊆ U := filter_subset _ _
  have avoid (V) (hv : V ∈ F) : Disjoint V T :=
    disjoint_left.mpr fun _ m e => (mem_sdiff.mp e).2 ((main _ hv).1 m)
  refine ⟨Spatial.join F T,⟨?_,?_,?_,?_,?_,?_⟩,T,?_⟩
  · intro V hv
    rcases mem_join.mp hv with u|⟨rfl,_⟩
    · exact (main _ u).1.trans wu
    · exact sdiff_subset
  · intro V hv
    rcases mem_join.mp hv with u|⟨rfl,g⟩
    · exact (main _ u).2.1
    · exact g
  · intro x hx
    by_cases v : x ∈ W
    · exact ⟨_,mem_join.mpr (.inl (mem_image_of_mem _ (mem_image_of_mem _ v))),
        f.mem.mpr ⟨hx,rfl⟩⟩
    have e : x ∈ T := mem_sdiff.mpr ⟨hx,v⟩
    exact ⟨T,mem_join.mpr (.inr ⟨rfl,x,e⟩),e⟩
  · intro V hv Y hy ne
    rcases mem_join.mp hv with a|⟨rfl,_⟩ <;> rcases mem_join.mp hy with c|⟨rfl,_⟩
    · obtain ⟨y,rfl⟩ := (main _ a).2.2
      obtain ⟨w,rfl⟩ := (main _ c).2.2
      apply disjoint_left.mpr
      intro x u v
      exact ne (congrArg _ ((f.mem.mp u).2.symm.trans (f.mem.mp v).2))
    · exact avoid _ a
    · exact (avoid _ c).symm
    · exact (ne rfl).elim
  · have bd : F.card ≤ D*2 := card_image_le.trans (f.children pack sub)
    unfold Spatial.join
    split
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right bd _)
    · omega
  · intro V hv
    right
    rcases mem_join.mp hv with g|⟨rfl,_⟩
    · obtain ⟨y,rfl⟩ := (main _ g).2.2
      exact narrow _
    · change U.card < W.card*2 at wide
      unfold T
      rw [card_sdiff_of_subset wu]
      omega
  · intro V hv ne _
    have c := (mem_join.mp hv).resolve_right (fun g => ne g.1)
    exact ⟨t,(main _ c).2.2⟩


end NetTree

end Voronoi.Log
