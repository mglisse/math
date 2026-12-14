import Voronoi.Anchors.Cells

/-!
# Finding a whole interval far from the inner witnesses
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

open Voronoi.Orders.Space

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V W : ι → Finset E}
variable {f : Grid S} {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

theorem find_scale (f : Grid S) (v : Rows f r T V W) (big : 1 < a) (l : a ≤ T.card) :
    ∃ t z, a ≤ (allIn f T V (t+1) z).card ∧
      ∀ w, (allIn f T V t w).card < a := by
  let P (t : ℕ) := ∃ z, a ≤ (allIn f T V t z).card
  have someScale : ∃ t, P t := by
    obtain ⟨t,c⟩ := f.root
    obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < T.card)
    obtain ⟨x,hx⟩ := v.full _ m
    refine ⟨t,f.point t x,l.trans (card_le_card ?_)⟩
    exact fun j h => mem_filter.mpr ⟨h,fun y hy => c _ (v.inside _ h hy) _ (v.inside _ m hx)⟩
  have pos : Nat.find someScale ≠ 0 := by
    intro e
    obtain ⟨z,h⟩ := Nat.find_spec someScale
    rw [e] at h
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_lt_of_lt big).trans_le h)
    obtain ⟨m,e⟩ := mem_filter.mp hi
    have d : width (V i) ≤ 0 := by
      apply width_le le_rfl
      intro x hx y hy
      have q : x = y := by simpa only [f.first] using (e _ hx).trans (e _ hy).symm
      rw [q,dist_self]
    exact (v.positive i m).not_ge d
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  obtain ⟨z,hz⟩ := Nat.find_spec someScale
  rw [e] at hz
  exact ⟨t,z,hz,fun w => lt_of_not_ge (fun q =>
    Nat.find_min someScale (show t < Nat.find someScale by omega) ⟨w,q⟩)⟩

theorem outside (h : Ranks f 0 r) (v : Rows f r T V W)
    (pack : Packing E (64*K+2) D) (sm : ∀ w, (allIn f T V t w).card < a)
    (big : D*2*(a+3) < T.card) (y : E) :
    ∃ i ∈ T, ∀ x ∈ V i, K*(64*f.scale t) ≤ dist x y := by
  let L := (S.image (f.point t)).filter fun z => dist z y ≤ (64*K+2)*f.scale t
  have l : L.card ≤ D*2 :=
    by
      have sep : Separate (S.image (f.point t)) (f.scale t) := by
        intro x hx z hz d
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
        exact f.apart t _ hu _ hv d
      exact sep.local_count pack (f.pos t) y (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
  by_contra! p
  have sub : T ⊆ L.biUnion (hitCell f T V t) := by
    intro i hi
    obtain ⟨x,m,g⟩ := p i hi
    have q := v.inside _ hi m
    refine mem_biUnion.mpr ⟨f.point t x,mem_filter.mpr
      ⟨mem_image_of_mem _ q,?_⟩,mem_filter.mpr ⟨hi,x,m,rfl⟩⟩
    linarith only [dist_triangle (f.point t x) x y,g,f.near t x q]
  have pay (z) (_ : z ∈ L) : (hitCell f T V t z).card ≤ a+3 :=
    (fringe h v t z).trans (Nat.add_le_add_right (sm z).le _)
  exact big.not_ge ((card_le_card sub).trans
    ((Storage.union_card_le _ _ pay).trans (Nat.mul_le_mul_right _ l)))

end
end Voronoi.Anchors
