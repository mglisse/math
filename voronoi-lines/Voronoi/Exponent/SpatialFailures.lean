import Voronoi.Exponent.SpatialSplit

/-!
# A packing bound for failures of the distant-witness condition

A failing child meets the set A of occurrences, and no point of A
is far from all its points. Apart from one child, its diameter lies
in a multiplicative range depending on M and K. All failing children
in one dyadic band together occupy a ball of controlled radius.
-/

namespace Voronoi.Exponent.Spatial

open Finset
open scoped Classical

variable {E : Type*} [MetricSpace E] {S T U V A : Finset E} {F G : Finset (Finset E)}
variable {ℓ M D : ℕ} {a K : ℝ} {x : E}

def Occupied (A U : Finset E) : Prop := ∃ x ∈ A, x ∈ U

def Far (A U : Finset E) (K : ℝ) : Prop :=
  ∃ x ∈ A, ∀ y ∈ U, K*width U ≤ dist x y

def Fails (A U : Finset E) (K : ℝ) : Prop := Occupied A U ∧ ¬ Far A U K

theorem Fails.close (f : Fails A U K) (hx : x ∈ A) :
    ∀ y ∈ U, dist y x ≤ (K+1)*width U := by
  intro y hy
  have b := f.2
  unfold Far at b
  push Not at b
  obtain ⟨z,hz,h⟩ := b x hx
  linarith only [dist_triangle_right y x z,dist_le hy hz,h]

theorem Fails.lower (f : Fails A U K) (pk : 0 ≤ K) :
    width A ≤ 2*(K+1)*width U := by
  obtain ⟨w,_,hw⟩ := f.1
  have p := nonneg U
  refine width_le (by positivity) ?_
  intro y hy z hz
  linarith only [f.close hy w hw,f.close hz w hw,dist_triangle_left y z w]

theorem Split.one_large (s : Split S F T ℓ M) (sub : G ⊆ F)
    (all : ∀ U ∈ G, Occupied A U ∧ gapFactor M*width A ≤ width U) : G.card ≤ 1 := by
  apply card_le_one.mpr
  intro U hu V hv
  obtain ⟨⟨x,xa,xu⟩,b⟩ := all U hu
  obtain ⟨⟨y,ya,yv⟩,d⟩ := all V hv
  by_contra ne
  have pg : 0 ≤ gapFactor M := by unfold gapFactor; positivity
  have e := mul_le_mul_of_nonneg_left (dist_le xa ya) pg
  exact (s.sep U (sub hu) V (sub hv) ne _ xu _ yv).elim
    (e.trans b).not_gt (e.trans d).not_gt

theorem Split.band (s : Split S F T ℓ M) (sub : G ⊆ F)
    (pk : 0 ≤ K) (pl : 0 < ℓ) (pa : 0 < a) (pack : Packing E (2*(K+1)) D)
    (all : ∀ U ∈ G, Fails A U K ∧ a ≤ width U ∧ width U ≤ 2*a) : G.card ≤ D := by
  rcases G.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  obtain ⟨U,hu⟩ := ne
  obtain ⟨x,hx,_⟩ := (all U hu).1.1
  have near (y : E) (hy : y ∈ G.biUnion id) : dist y x ≤ 2*(K+1)*a := by
    obtain ⟨V,hv,b⟩ := mem_biUnion.mp hy
    obtain ⟨f,_,hi⟩ := all V hv
    exact (f.close hx y b).trans ((mul_le_mul_of_nonneg_left hi
      (show 0 ≤ K+1 by positivity)).trans_eq (by ring))
  have sp := s.spaced G sub a fun V hv => (all V hv).2.1
  exact Nat.le_of_mul_le_mul_right ((s.count sub).trans (pack ℓ a pa x _ near sp)) pl

/-- Cover a multiplicative range by h successive factors of two. -/
theorem dyadic {ι : Type*} {f : ι → ℝ} {D : ℕ} {S : Finset ι}
    (band : ∀ U ⊆ S, ∀ b : ℝ, 0 < b → (∀ i ∈ U, b ≤ f i ∧ f i ≤ 2*b) → U.card ≤ D)
    (h : ℕ) (pa : 0 < a)
    (range : ∀ i ∈ S, a ≤ f i ∧ f i < 2^h*a) : S.card ≤ h*D := by
  induction h generalizing S a with
  | zero =>
    have empty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have g := range i hi
      simp only [pow_zero,one_mul] at g
      exact g.2.not_ge g.1
    simp [empty]
  | succ h ih =>
    let L := S.filter fun i => f i < 2*a
    let H := S.filter fun i => ¬ f i < 2*a
    have low : L.card ≤ D := band L (filter_subset _ _) a pa fun i hi =>
      ⟨(range i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2.le⟩
    have high : H.card ≤ h*D := by
      refine ih (a:=2*a) (fun U sub => band U (sub.trans (filter_subset _ _))) (by positivity) ?_
      intro i hi
      obtain ⟨e,g⟩ := mem_filter.mp hi
      exact ⟨le_of_not_gt g,(range _ e).2.trans_eq (by rw [pow_succ];ring)⟩
    have eq : L.card+H.card = S.card := card_filter_add_card_filter_not _
    rw [Nat.succ_mul]
    omega

/-- The extra child is the only one that can be too large for
the dyadic range. This includes the case of one occupied point. -/
theorem Split.failed {h : ℕ} (s : Split S F T ℓ M) (sub : G ⊆ F)
    (pk : 0 ≤ K) (pl : 0 < ℓ) (pack : Packing E (2*(K+1)) D)
    (levels : gapFactor M*(2*(K+1)) ≤ 2^h)
    (all : ∀ U ∈ G, Fails A U K) : G.card ≤ h*D+1 := by
  let L := G.filter fun U => width U < gapFactor M*width A
  let H := G.filter fun U => ¬ width U < gapFactor M*width A
  have high : H.card ≤ 1 := by
    refine s.one_large (A:=A) ((filter_subset _ _).trans sub) ?_
    intro U hu
    exact ⟨(all U (mem_filter.mp hu).1).1,le_of_not_gt (mem_filter.mp hu).2⟩
  have low : L.card ≤ h*D := by
    rcases L.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    obtain ⟨V,hv⟩ := ne
    have d := (s.full V (sub (mem_filter.mp hv).1)).2.2.trans (mem_filter.mp hv).2
    have pg : 0 < gapFactor M := by unfold gapFactor; positivity
    have p := pos_of_mul_pos_right d pg.le
    have pc : 0 < 2*(K+1) := by positivity
    refine dyadic (f:=width) ?_ h (div_pos p pc) ?_
    · intro Y y b pb range
      have yg : Y ⊆ G := y.trans (filter_subset _ _)
      exact s.band (yg.trans sub) pk pl pb pack (fun U hu => ⟨all _ (yg hu),range _ hu⟩)
    · intro U hu
      obtain ⟨ug,u⟩ := mem_filter.mp hu
      constructor
      · rw [div_le_iff₀ pc,mul_comm]
        exact (all U ug).lower pk
      · refine u.trans_le ?_
        rw [← mul_div_assoc,le_div_iff₀ pc]
        linarith only [mul_le_mul_of_nonneg_right levels p.le]
  have eq : L.card+H.card = G.card := card_filter_add_card_filter_not _
  omega

end Voronoi.Exponent.Spatial
