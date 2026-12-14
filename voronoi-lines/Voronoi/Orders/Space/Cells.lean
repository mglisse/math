import Voronoi.Orders.Space.Ranks

/-!
# Only two partial intervals at a cell boundary
-/

namespace Voronoi.Orders.Space

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V : ι → Finset E}
variable {f : NetTree S} {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

/-- The selected sets can have holes. We need only strict ordering
between different sets. -/
structure Intervals (S : Finset E) (r : E → ℕ) (T : Finset ι) (V : ι → Finset E) : Prop where
  full : ∀ i ∈ T, (V i).Nonempty
  inside : ∀ i ∈ T, V i ⊆ S
  sorted : ∀ i ∈ T, ∀ j ∈ T, i < j → ∀ x ∈ V i, ∀ y ∈ V j, r x < r y

omit [MetricSpace E] in
theorem Intervals.sub (v : Intervals S r T V) (s : U ⊆ T) : Intervals S r U V :=
  ⟨fun i a => v.full i (s a),fun i a => v.inside i (s a),
    fun i a j b => v.sorted i (s a) j (s b)⟩

def entire (f : NetTree S) (T : Finset ι) (V : ι → Finset E) (t : ℕ) (z : E) :=
  T.filter fun i => ∀ x ∈ V i, f.point t x = z

def meet (f : NetTree S) (T : Finset ι) (V : ι → Finset E) (t : ℕ) (z : E) :=
  T.filter fun i => ∃ x ∈ V i, f.point t x = z

theorem boundary (h : Compatible f 0 r) (v : Intervals S r T V) (t : ℕ) (z : E) :
    (meet f T V t z).card ≤ (entire f T V t z).card + 2 := by
  let W := meet f T V t z
  rcases W.eq_empty_or_nonempty with e|ne
  · rw [show meet f T V t z = ∅ from e]; simp
  let a := W.min' ne
  let b := W.max' ne
  obtain ⟨ma,x,hx,l⟩ := mem_filter.mp (show a ∈ W from min'_mem _ _)
  obtain ⟨mb,y,hy,u⟩ := mem_filter.mp (show b ∈ W from max'_mem _ _)
  have sub : W ⊆ insert a (insert b (entire f T V t z)) := by
    intro i hi
    have m := (mem_filter.mp hi).1
    rcases (min'_le _ _ hi).eq_or_lt with q|q
    · exact mem_insert.mpr (.inl q.symm)
    refine mem_insert.mpr (.inr ?_)
    rcases (le_max' _ _ hi).eq_or_lt with p|p
    · exact mem_insert.mpr (.inl p)
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨m,fun w hw => ?_⟩))
    have e := h.between t (Nat.zero_le _) x (v.inside _ ma hx) w (v.inside _ m hw)
      y (v.inside _ mb hy) (v.sorted _ ma _ m q _ hx _ hw).le
      (v.sorted _ m _ mb p _ hw _ hy).le (l.trans u.symm)
    exact e.symm.trans l
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1))

theorem singles (v : Intervals S r T V) (f : NetTree S) (z : E) :
    (entire f T V 0 z).card ≤ 1 := by
  apply card_le_one.mpr
  have no {i j : ι} (hi : i ∈ entire f T V 0 z) (hj : j ∈ entire f T V 0 z)
      (lt : i < j) : False := by
    obtain ⟨a,p⟩ := mem_filter.mp hi
    obtain ⟨b,q⟩ := mem_filter.mp hj
    obtain ⟨x,hx⟩ := v.full _ a
    obtain ⟨y,hy⟩ := v.full _ b
    have g := v.sorted _ a _ b lt _ hx _ hy
    have e : x = y := by simpa only [f.first] using (p _ hx).trans (q _ hy).symm
    exact (congrArg r e).not_lt g
  exact fun _ a _ b => le_antisymm (le_of_not_gt (no b a)) (le_of_not_gt (no a b))

theorem scale_exists (f : NetTree S) (v : Intervals S r T V) (big : 1 < a) (l : a ≤ T.card) :
    ∃ t z, a ≤ (entire f T V (t+1) z).card ∧
      ∀ w, (entire f T V t w).card < a := by
  let P (t : ℕ) := ∃ z, a ≤ (entire f T V t z).card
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
    exact big.not_ge (h.trans (singles v f z))
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  obtain ⟨z,hz⟩ := Nat.find_spec someScale
  rw [e] at hz
  exact ⟨t,z,hz,fun w => lt_of_not_ge (fun q =>
    Nat.find_min someScale (show t < Nat.find someScale by omega) ⟨w,q⟩)⟩

theorem far (h : Compatible f 0 r) (v : Intervals S r T V)
    (pack : Packing E (8*K+2) D) (sm : ∀ w, (entire f T V t w).card < a)
    (big : D*2*(a+2) < T.card) (y : E) :
    ∃ i ∈ T, ∀ x ∈ V i, K*(8*f.scale t) ≤ dist x y := by
  let L := (S.image (f.point t)).filter fun z => dist z y ≤ (8*K+2)*f.scale t
  have l : L.card ≤ D*2 :=
    f.local_count pack L y (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
  by_contra! p
  have sub : T ⊆ L.biUnion (meet f T V t) := by
    intro i hi
    obtain ⟨x,m,g⟩ := p i hi
    have q := v.inside _ hi m
    refine mem_biUnion.mpr ⟨f.point t x,mem_filter.mpr
      ⟨mem_image_of_mem _ q,?_⟩,mem_filter.mpr ⟨hi,x,m,rfl⟩⟩
    linarith only [dist_triangle (f.point t x) x y,g,f.near t x q]
  have pay (z) (_ : z ∈ L) : (meet f T V t z).card ≤ a+2 :=
    (boundary h v t z).trans (Nat.add_le_add_right (sm z).le _)
  exact big.not_ge ((card_le_card sub).trans
    ((Storage.union_card_le _ _ pay).trans (Nat.mul_le_mul_right _ l)))

end
end Voronoi.Orders.Space
