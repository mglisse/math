import Voronoi.Endpoint.Sites

/-!
# Bounding the number of splits while one event cell stays unchanged
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable [Nonempty ι] {z w : Tag α ι × Tag α ι} {v : Fork g A} {T : Finset ℕ}

namespace Grid

variable (g : Grid p)

omit [Nonempty ι] in
/-- Distinct discarded children along a product path still occupy
different cells at any common finer level. -/
theorem distinct_cells {V : Finset (E × E)}
    (h : ∀ t ∈ T, s < t ∧ ∃ j, g.joint e i j = t ∧ g.duo e s j ∈ V) :
    T.card ≤ V.card := by
  haveI : Nonempty ι := ⟨i⟩
  choose! j d a using fun t m => (h t m).2
  refine card_le_card_of_injOn (fun t => g.duo e s (j t)) (fun t m => a _ m) ?_
  intro r mr t mt p
  have x := (h r mr).1.trans_eq (d _ mr).symm
  have y := (h t mt).1.trans_eq (d _ mt).symm
  exact (d _ mr).symm.trans ((g.separate x y p).trans (d _ mt))

variable [Fintype ι]

omit [Nonempty ι] in
theorem sheet (pos : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (m : i ∈ A e) (a : Bool) (s : ℕ) :
    ∃ V : Finset (E × E), V.card ≤ D*2 ∧
      ∀ j ∈ A e, g.center (side a e) s j = g.center (side a e) s i →
        g.duo e s j ∈ V := by
  let f := fun y => if a then (y,g.center e.2 s i) else (g.center e.1 s i,y)
  refine ⟨_,card_image_le (f := f) |>.trans
    (g.within_card pack (side (!a) e) i (s+1)),?_⟩
  intro j u h
  refine mem_image.mpr ⟨_,g.across pos cmp u m h,?_⟩
  cases a <;> simp only [side,duo,f,Bool.not_false,Bool.not_true,if_true,
    Bool.false_eq_true,if_false] at h ⊢ <;> rw [h]

theorem span (pos : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (c : g.Due A P)
    (l : s ∈ T) (r : t ∈ T) (b : ∀ u ∈ T, s ≤ u ∧ u ≤ t)
    (m : ∀ u ∈ T, g.mark A z u)
    (q : g.bin P (side a z).1 s (ref (side a z)) =
         g.bin P (side a z).1 t (ref (side a z))) :
    T.card ≤ D*2+3 := by
  obtain ⟨_,i,h,_,_,y,_⟩ := m _ l
  have e : g.bin P (side a (labels z)) s i = g.bin P (side a (labels z)) t i := (g.same_bin P (y a)).trans (by
    rw [side_label,q,← side_label]
    exact (g.same_bin P (g.tracks y (b _ r).1 a)).symm)
  obtain ⟨V,v,w⟩ := g.sheet pos pack cmp h a s
  let R := g.outside A (labels z) a i s t
  have n : R.card ≤ 2 := g.outside_card c e
  have p := g.distinct_cells (e := labels z) (s := s) (i := i) (T := T.erase s)
    (V := V ∪ R.image (g.duo (labels z) s))
  have sub : (T.erase s).card ≤ (V ∪ R.image (g.duo (labels z) s)).card := by
    apply p
    intro u mu
    obtain ⟨d,a1⟩ := mem_erase.mp mu
    obtain ⟨p1,p2⟩ := b u a1
    obtain ⟨j,mj,g1,eq⟩ := g.discard (m _ a1) (g.tracks y p1)
    refine ⟨lt_of_le_of_ne p1 d.symm,j,eq,?_⟩
    by_cases same : g.center (side a (labels z)) s j = g.center (side a (labels z)) s i
    · exact mem_union_left _ (w _ mj same)
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
      ⟨mj,(g.tracks g1 p2 a).trans (g.tracks y (b _ r).1 a).symm,same⟩))
  have u := sub.trans ((card_union_le ..).trans (Nat.add_le_add v (card_image_le.trans n)))
  rw [card_erase_of_mem l] at u
  omega

end Grid

end
end Voronoi.Endpoint
