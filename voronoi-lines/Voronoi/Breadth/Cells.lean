import Voronoi.Anchors.Grid

/-!
# A bounded coloring for disjoint cells of many different sizes
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A T U : Finset E} {M : Finset ι}
variable {f : Grid A} {l : E → ℕ} {d : ι → ℝ} {V : ι → Finset E}
variable {x y z : E} {i j : ι} {t D b k n r : ℕ} {a s h B K : ℝ}

/-- l x is the level of the maximal claimed cell at x. -/
def Levels (f : Grid A) (l : E → ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ t, t ≤ l x → t ≤ l y → f.point t x = f.point t y → l x = l y

private structure Paint (f : Grid A) (l : E → ℕ) (K : ℝ) (later : ℕ → ℕ) (T : Finset E)
    (c : E → Fin (D*2+1)) : Prop where
  same : ∀ x ∈ T, ∀ y ∈ T, ∀ t, t ≤ l x → t ≤ l y →
    f.point t x = f.point t y → c x = c y
  diff : ∀ x ∈ T, ∀ y ∈ T, l x < l y → later (l x) ≤ l y → c x = c y →
    K*f.scale (later (l x)) ≤ dist x y

variable {later : ℕ → ℕ}

private theorem local_colors {c : E → Fin (D*2+1)} (a : Paint f l K later T c)
    (pack : Packing E (K+6) D) (sub : T ⊆ A) (p : U ⊆ T)
    (low : ∀ y ∈ U, t ≤ l y) (near : ∀ y ∈ U, dist y x ≤ (K+4)*f.scale t) :
    (U.image c).card ≤ D*2 := by
  let V := U.image (f.point t)
  have cut : Separate V (f.scale t) := by
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact f.apart t _ (sub (p hi)) _ (sub (p hj))
  have b : V.card ≤ D*2 := by
    apply cut.local_count pack (f.pos _) x (Subset.refl _)
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    linarith only [f.near t i (sub (p hi)),near i hi,dist_triangle (f.point t i) i x]
  have ok : ∀ u ∈ V, ∃ d, ∀ y ∈ U, f.point t y = u → d = c y := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact ⟨c i, fun y hy e => a.same _ (p hi) _ (p hy) t (low _ hi) (low _ hy) e.symm⟩
  choose! g good using ok
  refine le_trans (card_le_card_of_surjOn (s:=V) g ?_) b
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have v : f.point t i ∈ V := mem_image_of_mem _ hi
  exact ⟨_,v,good _ v i hi rfl⟩

private theorem greedy (h : Levels f l) (grow : ∀ v, v ≤ later v) (pack : Packing E (K+6) D) (sub : T ⊆ A) :
    ∃ c : E → Fin (D*2+1), Paint f l K later T c := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 0,⟨by simp,by simp⟩⟩
    obtain ⟨x,hx,w⟩ := exists_min_image T l ne
    let m := f.point (l x)
    let U := T.filter (fun y => m y ≠ m x)
    have su : U ⊆ T := filter_subset _ _
    have ss : U ⊂ T := (ssubset_iff_of_subset su).mpr ⟨x,hx,by simp [U]⟩
    obtain ⟨c,a⟩ := ih _ ss (su.trans sub)
    let W := U.filter (fun y => later (l x) ≤ l y ∧ dist y x ≤ (K+4)*f.scale (later (l x)))
    have lt : (W.image c).card < (univ : Finset (Fin (D*2+1))).card := by
      rw [card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le (local_colors a pack (su.trans sub) (filter_subset _ _)
        (fun _ z => (mem_filter.mp z).2.1) (fun _ z => (mem_filter.mp z).2.2))
    obtain ⟨b,_,unused⟩ := not_subset.mp (mt card_le_card lt.not_ge)
    let g := fun y => if m y = m x then b else c y
    have low {y} (p : y ∈ T) (e : m y = m x) : l x = l y :=
      h _ (sub hx) _ (sub p) _ le_rfl (w _ p) e.symm
    refine ⟨g,⟨?_,?_⟩⟩
    · intro y p z q t u v e
      by_cases eq : m y = m x
      · have d : m y = m z := f.coarser (u.trans (low p eq).ge) e
        simp only [g,← d,if_pos eq]
      have ne : m z ≠ m x := fun d => eq ((f.coarser (v.trans (low q d).ge) e).trans d)
      simp only [g,if_neg eq,if_neg ne]
      exact a.same _ (mem_filter.mpr ⟨p,eq⟩) _ (mem_filter.mpr ⟨q,ne⟩) t u v e
    · intro y p z q u d e
      have ne : m z ≠ m x := fun d => u.not_ge ((low q d).ge.trans (w _ p))
      unfold g at e
      rw [if_neg ne] at e
      by_cases eq : m y = m x
      · rw [if_pos eq] at e
        by_contra! deny
        rw [← low p eq] at deny d
        have n : dist y x ≤ 4*f.scale (l x) := by
          have a₁ : dist (m y) y ≤ 2*f.scale (l x) := f.near _ _ (sub p)
          rw [eq] at a₁
          have a₂ : dist (m x) x ≤ 2*f.scale (l x) := f.near _ _ (sub hx)
          linarith only [a₁,a₂,dist_triangle_left y x (m x)]
        exact unused (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨q,ne⟩,
          d,by linarith only [n,deny,dist_triangle_left z x y,f.grow (grow (l x))]⟩,e.symm⟩)
      rw [if_neg eq] at e
      exact a.diff _ (mem_filter.mpr ⟨p,eq⟩) _ (mem_filter.mpr ⟨q,ne⟩) u d e

/-- Choose how far above each cell to test for conflicts. Larger
cells reaching that level can be counted there, even when the ratio
of the two scales has no uniform bound. -/
theorem Levels.color_to (h : Levels f l) (grow : ∀ v, v ≤ later v) (pack : Packing E (K+6) D) :
    ∃ c : E → Fin (D*2+1), ∀ x ∈ A, ∀ y ∈ A,
      l x < l y → later (l x) ≤ l y → c x = c y → K*f.scale (later (l x)) ≤ dist x y := by
  obtain ⟨c,a⟩ := greedy h grow pack (Subset.refl A)
  exact ⟨c,a.diff⟩

theorem Levels.color (h : Levels f l) (pack : Packing E (K+6) D) :
    ∃ c : E → Fin (D*2+1), ∀ x ∈ A, ∀ y ∈ A,
      l x < l y → c x = c y → K*f.scale (l x) ≤ dist x y := by
  obtain ⟨c,a⟩ := h.color_to (later:=id) (fun _ => le_rfl) pack
  exact ⟨c,fun x m y n d => a x m y n d d.le⟩

end
end Voronoi.Breadth
