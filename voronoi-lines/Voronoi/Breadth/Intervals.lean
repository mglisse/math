import Voronoi.Orders.Space.Append

/-!
# Separated annuli in a prescribed order of real intervals
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι]
variable {T U : Finset ι} {V : ι → Finset ℝ} {a b k n t u D : ℕ} {K R w : ℝ}

structure Down (T : Finset ι) (V : ι → Finset ℝ) : Prop where
  full : ∀ i ∈ T, (V i).Nonempty
  less : ∀ i ∈ T, ∀ j ∈ T, i < j → ∀ x ∈ V i, ∀ y ∈ V j, y < x

theorem Down.sub (v : Down T V) (s : U ⊆ T) : Down U V :=
  ⟨fun _ h => v.full _ (s h),fun _ h _ g => v.less _ (s h) _ (s g)⟩

private theorem lost (T : Finset ι) (x : ι) : T.card ≤ (T.erase x).card+1 := by
  by_cases h : x ∈ T
  · rw [card_erase_of_mem h]; omega
  rw [erase_eq_of_notMem h]
  omega

/-- If a ball hits m+2 intervals, it contains the middle m
in their entirety. -/
theorem Down.middle (v : Down T V) {X : Finset ℝ} (f : ι → ℝ)
    (pick : ∀ i ∈ T, f i ∈ V i) (sub : X ⊆ T.image f) (cnt : X.card = n+2) :
    ∃ U ⊆ T, n ≤ U.card ∧ width (U.biUnion V) ≤ width X := by
  let W := T.filter (fun i => f i ∈ X)
  have size : n+2 ≤ W.card := by
    rw [← cnt]
    apply card_le_card_of_surjOn f
    intro x hx
    obtain ⟨i,m,e⟩ := mem_image.mp (sub hx)
    exact ⟨i,mem_filter.mpr ⟨m,e ▸ hx⟩,e⟩
  have ne : W.Nonempty := card_pos.mp (by omega)
  let a := W.min' ne
  let b := W.max' ne
  have ha := mem_filter.mp (show a ∈ W from min'_mem _ _)
  have hb := mem_filter.mp (show b ∈ W from max'_mem _ _)
  let U := (W.erase a).erase b
  have w : U ⊆ W := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨U,w.trans (filter_subset _ _),?_,?_⟩
  · unfold U
    have := lost W a
    have := lost (W.erase a) b
    omega
  have bounds (x) (hx : x ∈ U.biUnion V) : f b < x ∧ x < f a := by
    obtain ⟨i,m,e⟩ := mem_biUnion.mp hx
    have g := (mem_filter.mp (w m)).1
    have l : a < i := lt_of_le_of_ne (min'_le _ _ (w m))
      (mem_erase.mp (mem_erase.mp m).2).1.symm
    have r : i < b := lt_of_le_of_ne (le_max' _ _ (w m)) (mem_erase.mp m).1
    exact ⟨v.less _ g _ hb.1 r _ e _ (pick _ hb.1),v.less _ ha.1 _ g l _ (pick _ ha.1) _ e⟩
  apply width_le (nonneg _)
  intro x hx y hy
  have gap := dist_le ha.2 hb.2
  rw [Real.dist_eq] at gap ⊢
  obtain ⟨i,j⟩ := bounds x hx
  obtain ⟨k,l⟩ := bounds y hy
  exact abs_le.mpr ⟨by linarith only [i,l,(abs_le.mp gap).2],
    by linarith only [k,j,(abs_le.mp gap).2]⟩

theorem Down.outside (v : Down T V) (p : 0 < w) (pack : Packing ℝ K D)
    (many : D*(n+2) < T.card)
    (low : ∀ U ⊆ T, n ≤ U.card → w ≤ width (U.biUnion V)) :
    ∀ y, ∃ i ∈ T, ∀ x ∈ V i, K*w ≤ dist x y := by
  intro y
  by_contra! deny
  choose! f hf e using deny
  have inj : Set.InjOn f ↑T := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with u|u|u
    · exact False.elim ((v.less _ hi _ hj u _ (hf _ hi) _ (hf _ hj)).ne eq.symm)
    · exact u
    exact False.elim ((v.less _ hj _ hi u _ (hf _ hj) _ (hf _ hi)).ne eq)
  apply many.not_ge
  rw [← card_image_iff.mpr inj]
  refine pack (n+2) w p y _ ?_ ?_
  · intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact (e i h).le
  intro X z q
  obtain ⟨U,b,k,r⟩ := v.middle f hf z q
  linarith only [low U b k,r,nonneg X]

end
end Voronoi.Breadth
