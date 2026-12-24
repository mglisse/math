import Voronoi.Lending.Claim

/-!
# A constant palette separates whole groups at their pressure scale
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Exponent.Spatial Anchors Breadth
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {d t g a : ι → ℝ} {V : ι → Finset E}
variable {x y : E} {i j : ι} {n D : ℕ} {h : ℝ}


namespace Layout

theorem reserve [Nonempty ι] (b : Layout M V d t g a h)
    (pack : Packing E 8 n) (wide : Packing E (1+6) D) :
    ∃ (r : ι → ι) (c : ι → E → Hue n D),
      (∀ i ∈ M, r i ∈ M ∧ Uses V d h i (r i) ∧ (i ≠ r i → g i < g (r i))) ∧
      ∀ i ∈ M, ∀ j ∈ M, g (r i) < g (r j) →
        ∀ x ∈ V i, ∀ y ∈ V j, c i x = c j y → t (r i) ≤ dist x y := by
  let A := M.biUnion V
  have sub (i) (m : i ∈ M) : V i ⊆ A := fun _ p => mem_biUnion.mpr ⟨i,m,p⟩
  obtain ⟨G,cover⟩ := grids pack A
  let F (u : Fin (n*2+1)) := G u.val
  have fit (i) (m : i ∈ M) : ∃ u, (F u).Padded (V i) (d i) := by
    obtain ⟨k,a₀,v⟩ := cover _ (sub i m) _ (b.pos i m) (b.size _ m)
    exact ⟨⟨k,a₀⟩,v⟩
  choose! u l using fit
  choose C eq using fun k => Claims.uniform (M:=M) (V:=V) (F k) a 1
  choose col sep using fun k => color_next wide (C k)
  choose! r m z e w using fun i p => b.assign (C (u i)) sub (eq _) p (l i p)
  refine ⟨r,fun i x => (u i,col (u i) x),fun i p => ⟨m i p,z i p,e i p⟩,?_⟩
  intro i mi j mj gap x hx y hy c
  obtain ⟨c₁,c₂⟩ := Prod.mk.inj c
  have Y := w _ mj _ hy
  rw [← c₁] at Y c₂
  have X := w _ mi _ hx
  have lt := b.level (C (u i)) sub (m i mi) (m j mj) gap
  rw [← X,← Y] at lt
  obtain ⟨k,v,rise,s⟩ := sep _ _ (sub i mi hx) _ (sub j mj hy) lt c₂
  rw [X] at rise
  have q := b.ordered (C (u i)) sub (eq _) (m i mi) v rise
  linarith only [(b.gap _ (m i mi) _ v q).2,(C (u i)).size k,s]

end Layout

end
end Voronoi.Lending
