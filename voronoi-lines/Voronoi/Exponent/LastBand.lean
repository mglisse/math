import Voronoi.Exponent.CostRank
import Voronoi.Exponent.BoundedStars

/-!
# One band near the smaller endpoint and one at its largest neighbor
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

variable {W : S.label → S.label → Prop} {ρ : ℝ} {M : ℕ}

/-- An edge to a much larger endpoint, with a second, still larger neighbor. -/
def Outgrown (u : Node S N) (ρ : ℝ) (W : S.label → S.label → Prop) (x y : S.label) :=
  W x y ∧ u.cost x ≤ ρ*u.cost y ∧ ∃ z, W x z ∧ 10000000*u.cost y ≤ u.cost z

theorem two_bands (p : 0 < ρ) (small : ρ ≤ 1/10000000)
    (period : 1/ρ ≤ (2:ℝ)^M)
    (color : ∀ ⦃x y v w⦄, W x y → W v w →
      Dyadic.color M (u.cost y) = Dyadic.color M (u.cost w))
    (ord : ∀ ⦃x y⦄, W x y → u.cost x ≤ u.cost y)
    (rule : Banded u W q l ρ)
    (stars : Sparse univ (Outgrown u ρ W) q 2) :
    Sparse univ W q (3*l+2) := by
  let idx (y : S.label) := Dyadic.idx (u.cost y)
  have jump ⦃x y z⦄ (e : W x y) (f : W x z) (lt : idx y < idx z) :
      u.cost y < ρ*u.cost z ∧ 10000000*u.cost y ≤ u.cost z := by
    have r := Dyadic.gap period (u.cost_pos y) (u.cost_pos z) (color e f) lt
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ p,mul_comm _ ρ] at r
    exact ⟨r,by linarith only [r,mul_le_mul_of_nonneg_right small (u.cost_pos z).le]⟩
  let A (x : S.label) := (univ.filter fun y => W x y ∧ ρ*u.cost y < u.cost x).image idx
  let B (x : S.label) := (univ.filter fun y => W x y ∧
    ∀ z, W x z → idx z ≤ idx y).image idx
  have one (x : S.label) : (A x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨e,ey⟩ := (mem_filter.mp hy).2
    obtain ⟨f,fz⟩ := (mem_filter.mp hz).2
    exact le_antisymm (le_of_not_gt fun h => ((ord f).trans_lt (jump f e h).1).not_ge ey.le)
      (le_of_not_gt fun h => ((ord e).trans_lt (jump e f h).1).not_ge fz.le)
  have last (x : S.label) : (B x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨e,ey⟩ := (mem_filter.mp hy).2
    obtain ⟨f,fz⟩ := (mem_filter.mp hz).2
    exact le_antisymm (fz y e) (ey z f)
  let L (x : S.label) := insert (idx x) (A x ∪ B x)
  let H (x y : S.label) := W x y ∧ ¬ Outgrown u ρ W x y
  have cheap : Sparse univ H q (3*l) := by
    refine Sparse.collect L (fun k x y => W x y ∧ idx y = k) ?_ ?_ ?_
    · intro x
      exact (card_insert_le ..).trans (Nat.succ_le_succ
        ((Finset.card_union_le ..).trans (Nat.add_le_add (one x) (last x))))
    · rintro x y ⟨e,h⟩
      refine ⟨idx y,mem_insert_of_mem ?_,mem_insert_self _ _,e,rfl⟩
      apply mem_union.mpr
      rcases lt_or_ge (ρ*u.cost y) (u.cost x) with a|a
      · exact .inl (mem_image_of_mem idx (mem_filter.mpr ⟨mem_univ _,e,a⟩))
      refine .inr (mem_image_of_mem idx (mem_filter.mpr ⟨mem_univ _,e,fun z f => ?_⟩))
      exact le_of_not_gt fun r => h ⟨e,a,z,f,(jump e f r).2⟩
    · intro k
      refine rule _ (d:=2*(2:ℝ)^k) (by positivity) ?_
      intro x y g
      obtain ⟨e,h⟩ := g
      rw [← h]
      obtain ⟨a,b⟩ := Dyadic.band (u.cost_pos y) rfl
      refine ⟨e,?_,b⟩
      change ρ*(2*(2:ℝ)^Dyadic.idx (u.cost y)) ≤ _
      rw [← mul_assoc]
      exact le_trans (mul_le_of_le_one_left (by positivity) (show ρ*2 ≤ 1 by linarith only [small])) a
  exact (cheap.union stars).mono fun _ _ g =>
    (or_iff_not_imp_right.mpr fun h => ⟨g,h⟩)

end Voronoi.Exponent.NearFoot
