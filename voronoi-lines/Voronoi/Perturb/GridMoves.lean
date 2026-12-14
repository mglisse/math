import Voronoi.Perturb.GridChoice
import Voronoi.Perturb.VelocityCuts

/-!
# Meeting all velocity conditions after arbitrarily small translations
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

namespace Grid

variable {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def combine (d : ι → W) (x : ι → Fin n) (s : ℝ) :=
  ∑ i, (s*(x i : ℝ)) • d i

theorem vary (d : ι → W) (x : ι → Fin n) (s : ℝ) (i : ι) :
    ∃ b : W, ∀ k, combine d (setAt x i k) s = b + (s*(k:ℝ)) • d i := by
  refine ⟨∑ j ∈ Finset.univ.erase i, (s*(x j : ℝ)) • d j,?_⟩
  intro k
  unfold combine
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  · exact sum_congr rfl fun j hj => by simp [setAt,Ne.symm (mem_erase.mp hj).1]
  · simp [setAt]

theorem near (d : ι → W) (P : ι → W → Prop)
    (thin : ∀ i b, ∃ C : Finset ℝ, C.card ≤ m ∧ ∀ t ∉ C, P i (b + t • d i))
    {V : Set W} (v : V ∈ 𝓝 0) : ∃ w ∈ V, ∀ i, P i w := by
  let n := Fintype.card ι * m + 1
  have good : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x : ι → Fin n, combine d x s ∈ V := by
    refine eventually_all.mpr ?_
    intro x
    have h : Continuous (combine d x) := by unfold combine; fun_prop
    apply h.continuousAt.preimage_mem_nhds
    simpa [combine] using v
  obtain ⟨s,h,hs⟩ := ((good.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
  have ps : 0 < s := hs
  have bad (i) (x : ι → Fin n) :
      (Finset.univ.filter fun k => ¬ P i (combine d (setAt x i k) s)).card ≤ m := by
    obtain ⟨b,e⟩ := vary d x s i
    obtain ⟨C,c,k⟩ := thin i b
    refine le_trans (Finset.card_le_card_of_injOn (fun l : Fin n => s*(l:ℝ)) ?_ ?_) c
    · intro l hl
      exact by_contra fun z => (mem_filter.mp (Finset.mem_coe.mp hl)).2 (by rw [e]; exact k _ z)
    · intro l _ r _ eq
      exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ ps.ne' eq))
  obtain ⟨x,g⟩ := avoid (fun i x => P i (combine d x s))
    (show Fintype.card ι * m < n by unfold n; omega) bad
  exact ⟨_,h x,g⟩

end Grid

theorem all_moves {ι : Type} [Fintype ι] [Fintype α] (L : α → Site R3)
    (labels : ι → Finset α) (d : ι → α → R3) {V : Set (α → Site R3)}
    (v : V ∈ 𝓝 L) :
    ∃ b : α → R3, translate L b ∈ V ∧ ∀ i, ∀ x ∈ ties (translate L b) (labels i),
      Compatible (translate L b) (labels i) x (d i) := by
  let P (i) (b : α → R3) := ∀ x ∈ ties (translate L b) (labels i),
    Compatible (translate L b) (labels i) x (d i)
  have w : translate L ⁻¹' V ∈ 𝓝 0 :=
    (translate_cont L).continuousAt.preimage_mem_nhds (by rw [translate_zero]; exact v)
  obtain ⟨m,c⟩ := Motion.cuts α
  apply Grid.near d P (m:=m) _ w
  intro i b
  obtain ⟨C,l,h⟩ := c (translate L b) (labels i) (d i)
  refine ⟨C,l,?_⟩
  intro t ht
  have e : translate L (b + t • d i) = travel (translate L b) (d i) t := by
    funext j
    simp [translate,travel]
  unfold P
  rw [e]
  exact h t ht

end Voronoi.Exponent
