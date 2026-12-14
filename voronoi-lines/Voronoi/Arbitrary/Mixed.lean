import Voronoi.Arbitrary.Groups

/-!
# Two mixed centers per intersecting pair
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem Coincide.orth (h : Coincide L T x i j) :
    inner ℝ (L j).u ((L i).residual x) = 0 := by
  rw [Site.residual,h.eq]
  exact (L j).residual_orth x

theorem Coincide.parallel (h : Coincide L T x i j) (g : Coincide L U y i j)
    (d : Distinct L) (ne : (L i).residual x ≠ 0) :
    ∃ t : ℝ, (L i).residual y = t • (L i).residual x :=
  normals (d i j h.ne _ h.eq) ne ((L i).residual_orth x) h.orth
    ((L i).residual_orth y) g.orth

variable [Fintype α] {A : Finset R3}

theorem Mixed.outward (h : Mixed L x) (hi : i ∈ winners L x) (p : 0 < t) :
    i ∉ winners L (x + t • (L i).residual x) := by
  obtain ⟨j,hj,e⟩ := other_foot h.1 i
  have q := (L i).tie_dot (L j) x ((exact_winners _ _).tie hi hj)
  have f : t * inner ℝ ((L i).foot x - (L j).foot x) ((L i).residual x) < 0 := by
    rw [q]
    have a := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    exact mul_neg_of_pos_of_neg p (by nlinarith only [sq_pos_of_pos a])
  intro m
  have g := (exact_winners _ _).win m j
  rw [expand_score,expand_score,(L i).residual_orth, (exact_winners _ _).tie hi hj] at g
  rw [inner_sub_left] at f
  linarith only [g,f,sq_nonneg (t*inner ℝ (L j).u ((L i).residual x))]

theorem Mixed.extent (h : Mixed L x) (hi : i ∈ winners L x)
    (m : i ∈ winners L y) (a : (L i).foot x = (L i).foot y)
    (f : (L i).residual y = t • (L i).residual x) : t ≤ 1 := by
  by_contra! p
  have u := h.outward hi (sub_pos.mpr p)
  have e : y = x + (t-1) • (L i).residual x := by
    rw [sub_smul,one_smul,← f,Site.residual,Site.residual,a]
    abel
  exact u (e ▸ m)

theorem Mixed.same_side (h : Mixed L x) (g : Mixed L y)
    (hi : i ∈ winners L x) (m : i ∈ winners L y) (a : (L i).foot x = (L i).foot y)
    (f : (L i).residual y = t • (L i).residual x) (p : 0 < t) : y = x := by
  have c := h.extent hi m a f
  have b : t⁻¹ ≤ 1 := g.extent m hi a.symm (by rw [f,inv_smul_smul₀ p.ne'])
  have l : 1 ≤ t := by
    simpa only [inv_mul_cancel₀ p.ne',one_mul] using mul_le_mul_of_nonneg_right b p.le
  rw [le_antisymm c l,one_smul,Site.residual,Site.residual,a] at f
  exact sub_left_inj.mp f

theorem mixed_count (d : Distinct L)
    (h : ∀ x ∈ A, Mixed L x ∧ Coincide L (winners L x) x i j) : A.card ≤ 2 := by
  by_cases ne : A.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨e,b⟩ := h x hx
    have neg (y) (m : y ∈ A.erase x) :
        ∃ t : ℝ, t < 0 ∧ (L i).residual y = t • (L i).residual x := by
      obtain ⟨a,q⟩ := mem_erase.mp m
      obtain ⟨g,f⟩ := h y q
      obtain ⟨t,c⟩ := b.parallel f d (e.positive b.left)
      refine ⟨t,?_,c⟩
      rcases lt_trichotomy t 0 with l|u|v
      · exact l
      · rw [u,zero_smul] at c
        exact False.elim (g.positive f.left c)
      · exact False.elim (a (e.same_side g b.left f.left (d.contact b.ne b.eq f.eq) c v))
    have l : (A.erase x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro y hy z hz
      obtain ⟨u,pu,fy⟩ := neg y hy
      obtain ⟨v,pv,fz⟩ := neg z hz
      obtain ⟨gy,ey⟩ := h y (mem_erase.mp hy).2
      obtain ⟨gz,ez⟩ := h z (mem_erase.mp hz).2
      apply gz.same_side gy ez.left ey.left (d.contact b.ne ez.eq ey.eq) _ (div_pos_of_neg_of_neg pu pv)
      rw [fy,fz,smul_smul,div_mul_cancel₀ _ pv.ne]
    rw [card_erase_of_mem hx] at l
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end Voronoi.Arbitrary
