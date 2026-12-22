import Voronoi.Breadth.Claims

/-!
# Reserving a larger diameter without splitting the contact set
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A T U : Finset E} {M : Finset ι}
variable {f : Grid A} {l : E → ℕ} {d : ι → ℝ} {V : ι → Finset E}
variable {x y z : E} {i j : ι} {t D b k n r : ℕ} {a s h B K : ℝ}

def Uses (V : ι → Finset E) (d : ι → ℝ) (h : ℝ) (i j : ι) :=
  i = j ∨ (128*d i < h*d j ∧ ∃ y ∈ V j, ∀ x ∈ V i, dist x y ≤ 4*h*d j)

abbrev Hue (n D : ℕ) := Fin (n*2+1) × Fin (D*2+1)

theorem reserve [Nonempty ι] (pack : Packing E 8 n)
    (wide : Packing E (K+6) D) (p : 0 < h) (s : h ≤ 1) (pk : 0 ≤ K) (z : 16*B ≤ K*h)
    (V : ι → Finset E) (d : ι → ℝ) (M : Finset ι)
    (u : ∀ i ∈ M, (V i).Nonempty) (pd : ∀ i ∈ M, 0 < d i)
    (e : ∀ i ∈ M, 0 < width (V i) ∧ width (V i) ≤ d i) :
    ∃ (r : ι → ι) (c : ι → E → Hue n D),
      (∀ i ∈ M, r i ∈ M ∧ Uses V d h i (r i)) ∧
      ∀ i ∈ M, ∀ j ∈ M, 2048*d (r i) < h*d (r j) →
        ∀ x ∈ V i, ∀ y ∈ V j, c i x = c j y → B*d (r i) ≤ dist x y := by
  let A := M.biUnion V
  have sub (i) (m : i ∈ M) : V i ⊆ A := fun _ a => mem_biUnion.mpr ⟨i,m,a⟩
  obtain ⟨G,cover⟩ := grids pack A
  let F (t : Fin (n*2+1)) := G t.val
  have fit (i) (m : i ∈ M) : ∃ t, (F t).Padded (V i) (d i) := by
    obtain ⟨k,a,t,b,v⟩ := cover _ (sub i m) _ (e i m).1 rfl
    exact ⟨⟨k,a⟩,t,b.trans (mul_le_mul_of_nonneg_left (e i m).2 (by norm_num)),v⟩
  choose! g l using fit
  let C := fun t => Classical.choice (Claims.make (M:=M) (V:=V) (F t) d h)
  choose col sep using fun t => (C t).levels.color wide
  have assign (i) (m : i ∈ M) : ∃ j ∈ M, Uses V d h i j ∧ ∀ x ∈ V i,
      h*d j ≤ 16*(F (g i)).scale ((C (g i)).level x) ∧
        (F (g i)).scale ((C (g i)).level x) ≤ 128*d j :=
    (C (g i)).assign sub p s m (u _ m) (l _ m)
  choose! r a b w using assign
  refine ⟨r,fun i x => (g i,col (g i) x),fun i m => ⟨a i m,b i m⟩,?_⟩
  intro i m j v gap x hx y hy t
  obtain ⟨r₁,r₂⟩ := Prod.mk.inj t
  have W := w _ v _ hy
  rw [← r₁] at W r₂
  have b₁ := w _ m _ hx
  have lt : (C (g i)).level x < (C (g i)).level y := by
    by_contra! deny
    linarith only [gap,b₁.2,W.1,(F (g i)).grow deny]
  linarith only [mul_le_mul_of_nonneg_right z (pd _ (a i m)).le,
    mul_le_mul_of_nonneg_left b₁.1 pk,sep _ _ (sub _ m hx) _ (sub _ v hy) lt r₂]

/-- Every band may reuse the same palette. -/
theorem reserve_bands_le [Nonempty ι] (pack : Packing E 8 n)
    (wide : Packing E (K+6) D) (p : 0 < h) (s : h ≤ 1) (pk : 0 ≤ K) (z : 16*B ≤ K*h)
    (V : ι → Finset E) (d : ι → ℝ) (M : Finset ι) (β : ι → ℤ)
    (u : ∀ i ∈ M, (V i).Nonempty) (pd : ∀ i ∈ M, 0 < d i)
    (e : ∀ i ∈ M, 0 < width (V i) ∧ width (V i) ≤ d i) :
    ∃ (r : ι → ι) (c : ι → E → Hue n D),
      (∀ i ∈ M, r i ∈ M ∧ β (r i) = β i ∧ Uses V d h i (r i)) ∧
      ∀ i ∈ M, ∀ j ∈ M, β i = β j → 2048*d (r i) < h*d (r j) →
        ∀ x ∈ V i, ∀ y ∈ V j, c i x = c j y → B*d (r i) ≤ dist x y := by
  let H := fun t => M.filter (fun i => β i = t)
  choose r c good high using fun t => reserve pack wide p s pk z V d (H t)
    (fun i b => u i (mem_filter.mp b).1) (fun i b => pd i (mem_filter.mp b).1)
    (fun i b => e i (mem_filter.mp b).1)
  have f (i) (m : i ∈ M) : i ∈ H (β i) := mem_filter.mpr ⟨m,rfl⟩
  refine ⟨fun i => r (β i) i,fun i => c (β i) i,?_,?_⟩
  · intro i m
    obtain ⟨a,b⟩ := good _ _ (f _ m)
    exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2,b⟩
  intro i m j v t
  simp only [← t]
  exact high _ _ (f _ m) _ (mem_filter.mpr ⟨v,t.symm⟩)

/-- Every band may reuse the same palette. -/
theorem reserve_bands [Nonempty ι] (pack : Packing E 8 n)
    (wide : Packing E (K+6) D) (p : 0 < h) (s : h ≤ 1) (pk : 0 ≤ K) (z : 16*B ≤ K*h)
    (V : ι → Finset E) (d : ι → ℝ) (M : Finset ι) (β : ι → ℤ)
    (u : ∀ i ∈ M, (V i).Nonempty) (pd : ∀ i ∈ M, 0 < d i)
    (e : ∀ i ∈ M, width (V i) = d i) :
    ∃ (r : ι → ι) (c : ι → E → Hue n D),
      (∀ i ∈ M, r i ∈ M ∧ β (r i) = β i ∧ Uses V d h i (r i)) ∧
      ∀ i ∈ M, ∀ j ∈ M, β i = β j → 2048*d (r i) < h*d (r j) →
        ∀ x ∈ V i, ∀ y ∈ V j, c i x = c j y → B*d (r i) ≤ dist x y :=
  reserve_bands_le pack wide p s pk z V d M β u pd fun i m => ⟨(e i m).symm ▸ pd i m,(e i m).le⟩

end
end Voronoi.Breadth

