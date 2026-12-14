import Voronoi.Perturb.Rank

/-!
# Full differential rank after a small translation
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

noncomputable def axis : Fin 3 → R3 :=
  ![Frame.euclidean.N,Frame.euclidean.T,Frame.euclidean.e]

theorem some_axis {r : R3} (ne : r ≠ 0) : ∃ k, inner ℝ r (axis k) ≠ 0 := by
  by_contra! h
  have a : inner ℝ r Frame.euclidean.N = 0 := h 0
  have b : inner ℝ r Frame.euclidean.T = 0 := h 1
  have c : inner ℝ r Frame.euclidean.e = 0 := h 2
  exact ne (by simpa only [a,b,c,zero_smul,add_zero] using Frame.euclidean.split r)

noncomputable def single (i : α) (v : E) := fun j => if i = j then v else 0

theorem Compatible.single_move (h : Compatible L T x (single a y))
    (nz : inner ℝ ((L a).residual x) y ≠ 0) (c : ℝ) :
    ∃ d : E, ∀ i ∈ T, ∀ j ∈ T,
      inner ℝ ((L i).foot x - (L j).foot x) d =
        (if a = i then c else 0) - (if a = j then c else 0) := by
  obtain ⟨d,w⟩ := h
  let b := inner ℝ ((L a).residual x) y
  have scale : (-c/b)*b = -c := div_mul_cancel₀ _ nz
  have f (i) : inner ℝ ((L i).residual x) (single a y i) =
      if a = i then b else 0 := by
    by_cases e : a = i
    · subst i; simp [single,b]
    · simp [single,e]
  refine ⟨(-c/b) • d,?_⟩
  intro i hi j hj
  have g := w i hi j hj
  rw [inner_sub_right,inner_sub_right,f,f] at g
  have u : inner ℝ ((L i).foot x - (L j).foot x) d =
      (if a = j then b else 0) - (if a = i then b else 0) := by
    simp only [Site.residual,inner_sub_left] at g ⊢
    linarith only [g]
  rw [real_inner_smul_right,u,mul_sub]
  split_ifs <;> simp only [scale,mul_zero] <;> ring

theorem velocity_rank {L : α → Site R3} {x : R3}
    (nz : ∀ i ∈ T, (L i).residual x ≠ 0)
    (test : ∀ i k, Compatible L T x (single i (axis k))) :
    Regular L T x := by
  intro c
  have basis (i) (hi : i ∈ T) : ∃ d : R3, ∀ a ∈ T, ∀ b ∈ T,
      inner ℝ ((L a).foot x - (L b).foot x) d =
        (if i = a then c i else 0) - (if i = b then c i else 0) := by
    obtain ⟨k,e⟩ := some_axis (nz i hi)
    exact (test i k).single_move e (c i)
  choose! v use using basis
  refine ⟨∑ i ∈ T, v i,?_⟩
  intro a ha b hb
  rw [inner_sum,Finset.sum_congr rfl (fun i hi => use i hi a ha b hb),sum_sub_distrib]
  simp [ha,hb]

theorem small_translation [Fintype α] (L : α → Site R3)
    {V : Set (α → Site R3)} (h : V ∈ 𝓝 L) :
    ∃ b : α → R3, translate L b ∈ V ∧ Transverse (translate L b) := by
  let I := Finset α × α × Fin 3
  obtain ⟨b,w,g⟩ := all_moves L (fun i : I => i.1) (fun i => single i.2.1 (axis i.2.2)) h
  exact ⟨b,w,fun T x tie nz => velocity_rank nz (fun i k => g (T,i,k) _ tie)⟩

def Angles (L : α → Site E) :=
  ∀ i j, i ≠ j → -1 < inner ℝ (L i).u (L j).u ∧ inner ℝ (L i).u (L j).u < 1

theorem Transverse.generic {L : α → Site R3} (h : Transverse L) (ang : Angles L) :
    Generic L := by
  have sk : Skew L := ⟨fun _ _ d => h.disjoint d,ang⟩
  have q (T) (x) (w : Exact L T x) (two : 1 < T.card) : Regular L T x := by
    obtain ⟨r,d,m⟩ := w.mark sk two
    exact h T x w.tied fun i hi => norm_ne_zero_iff.mp
      ((m.radius i hi).trans_ne m.positive.ne')
  refine ⟨sk,?_,fun T x w n => q T x w (by omega)⟩
  intro T x w
  by_cases two : 1 < T.card
  · exact (q T x w two).card
  · omega

end Voronoi.Exponent
