import Voronoi.Breadth.Reserve

/-!
# Coloring at the next occupied scale
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Exponent.Spatial Anchors Breadth
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {d t g a : ι → ℝ} {V : ι → Finset E}
variable {x y : E} {i j : ι} {n D : ℕ} {h : ℝ}


/-- Between successive occupied levels we can ask for separation
at the larger scale. The number of colors is still bounded. -/
theorem color_next (pack : Packing E (1+6) D) (p : Claims f M V a 1) :
    ∃ c : E → Fin (D*2+1), ∀ x ∈ A, ∀ y ∈ A, p.level x < p.level y → c x = c y →
      ∃ j ∈ M, p.level x < p.q j ∧ f.scale (p.q j) ≤ dist x y := by
  have pick (l : ℕ) : ∃ k, l ≤ k ∧ ∀ j ∈ M, l < p.q j →
      k ≤ p.q j ∧ ∃ i ∈ M, l < p.q i ∧ p.q i = k := by
    rcases (M.filter (fun i => l < p.q i)).eq_empty_or_nonempty with z|s
    · exact ⟨l,le_rfl,fun _ m e => False.elim (notMem_empty _ (z ▸ mem_filter.mpr ⟨m,e⟩))⟩
    obtain ⟨u,b,r⟩ := exists_min_image _ p.q s
    obtain ⟨m,e⟩ := mem_filter.mp b
    exact ⟨_,e.le,fun _ v w => ⟨r _ (mem_filter.mpr ⟨v,w⟩),u,m,e,rfl⟩⟩
  choose later b v using pick
  obtain ⟨c,z⟩ := p.levels.color_to b pack
  refine ⟨c,?_⟩
  intro x m y r e o
  obtain ⟨l,i,j,k,u⟩ := v _ _ (p.here _ r) e
  refine ⟨i,j,k,?_⟩
  rw [u]
  simpa only [one_mul] using z _ m _ r e l o

theorem bottom_le (f : Grid A) (s : V i ⊆ A) (p : 0 < d i) (w : width (V i) = d i) :
    f.scale 0 ≤ d i := by
  have size : 1 < (V i).card := by
    by_contra! h
    have l : width (V i) ≤ 0 := width_le le_rfl (fun x hx y hy => by
      rw [card_le_one.mp h _ hx _ hy,dist_self])
    exact p.not_ge (w.ge.trans l)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have b := f.apart 0 _ (s hx) _ (s hy)
  rw [f.first,f.first] at b
  exact (b ne).trans ((dist_le hx hy).trans_eq w)

end
end Voronoi.Lending
