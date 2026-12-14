import Voronoi.Exponent.LowRole
import Voronoi.Exponent.Links

/-!
# Both tests on a vertical segment

The first conclusion is an order of the labels with no alternating
edges. The second is a leaf on one of the two sides. The choice
between them can use a single horizontal chord.
-/

namespace Voronoi.Exponent.Tall

open Height Local Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {i : α} {j : β} {X : E} {H K c ξ γ J μ σ : ℝ} {u : Units E}
variable {n D : ℕ} {a : ℕ → ℝ} {V : Finset ι} {l : ι → α} {m : ι → β}

structure Proper (A : α → Site E) (B : β → Site E) (X : E) : Prop where
  skew : ∀ k t, k ≠ t → (Sum.elim A B k).foot X ≠ (Sum.elim A B t).foot X
  angles : ∀ k t, k ≠ t → -1 < inner ℝ (Sum.elim A B k).u (Sum.elim A B t).u ∧
    inner ℝ (Sum.elim A B k).u (Sum.elim A B t).u < 1

structure AtBase (u : Units E) (X : E) (A : α → Site E) (B : β → Site E)
    (i : α) (j : β) (H K c ξ : ℝ) : Prop where
  low : Low u X H K ξ
  left : Role u X A i H K c ξ
  right : Role u X B j H K c ξ
  tie : (A i).score X = (B j).score X
  proper : Proper A B X

variable [Fintype α] [Fintype β]

theorem AtBase.leaf (t : AtBase u X A B i j H K c ξ) (seed : Frame E)
    (b : Bounds K γ J) (len : 1/J ≤ c) (budget : Uniform J μ σ n a)
    (gap : γ ≤ ‖axis u.s.N X (A i)-axis u.s.N X (B j)‖)
    (small : 4*ξ ≤ γ) (fine : 3*ξ ≤ μ)
    (wins : BipartiteWins u.s (u.query X) u.s.N 0 (u.site ∘ A) (u.site ∘ B) V l m n σ a)
    (cuts : CutBound u.s (u.site ∘ A) (u.site ∘ B) V l m D)
    (many : D + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    ∃ z ∈ V, (∀ x ∈ V, l x = l z → x = z) ∨ (∀ x ∈ V, m x = m z → x = z) := by
  have lg := t.low.margin (t.left.data i) (t.right.data j) t.tie (small.trans gap)
  have rg := t.low.margin (t.right.data j) (t.left.data i) t.tie.symm
    ((small.trans gap).trans_eq (norm_sub_rev _ _))
  rw [← neg_sub,norm_neg,inner_neg_left,abs_neg] at rg
  have lhs := t.left.base t.low b len gap lg fine
    (fun k a ne => t.proper.skew (.inl k) (.inl a) (fun h => ne (Sum.inl.inj h)))
  have rhs := t.right.base t.low b len gap rg fine
    (fun k a ne => t.proper.skew (.inr k) (.inr a) (fun h => ne (Sum.inr.inj h)))
  have pj : 0 < J := by linarith only [b.big]
  refine budget.leaf seed wins lhs rhs (b.sep.trans gap) ?_ ?_ ?_ ?_ cuts many ne simple
  · rw [real_inner_comm,← alt,map_sub,axis,axis,Height.right u.s.unit,Height.right u.s.unit,sub_zero]
  · rw [u.s.unit,div_le_iff₀ pj]
    linarith only [b.big]
  · rw [u.s.unit]
    linarith only [b.big]
  · rw [norm_zero]
    exact pj.le

theorem AtBase.order (t : AtBase u X A B i j H K c ξ) (seed : Frame E)
    (big : 2 ≤ J) (len : 1/J ≤ c) (budget : CloseUniform J 1 μ σ n a)
    (gap : ‖axis u.s.N X (A i)-axis u.s.N X (B j)‖ ≤ γ) (fine : 3*ξ+γ ≤ μ)
    (wins : BipartiteWins u.s (u.query X) u.s.N 0 (u.site ∘ A) (u.site ∘ B) V l m n σ a)
    (cuts : CloseCuts u.s (Sum.elim (u.site ∘ A) (u.site ∘ B)) Finset.univ (Link V l m) D)
    (many : D + (Fintype.card α + Fintype.card β)^2 < n) :
    ∃ p : α ⊕ β → ℝ, Function.Injective p ∧ NoAlternation (Link V l m) Finset.univ p := by
  let R := rad u.s.N X (A i)
  have pj : 0 < J := by linarith only [big]
  have low : 1/J ≤ ‖R‖ := len.trans t.left.ref_length
  have pr := (one_div_pos.mpr pj).trans_le low
  obtain ⟨g,gn,gt,ge⟩ := frame u.s seed pr (rad_hor u.s.unit X (A i))
  have dir : Transverse g u.s.N 1 0 :=
    ⟨by rw [one_smul,zero_smul,add_zero,gt],zero_lt_one,le_rfl,by norm_num⟩
  have v : 1/J ≤ 1 := by rw [div_le_iff₀ pj]; linarith
  let F := Sum.elim (u.site ∘ A) (u.site ∘ B)
  have eq (k : α ⊕ β) : F k = u.site (Sum.elim A B k) := by cases k <;> rfl
  have bv (k : α ⊕ β) (_ : k ∈ Finset.univ) : ‖u.s.v (F k)‖ ≤ J := by
    cases k with
    | inl a => exact (t.low.vector (t.left.data a)).trans big
    | inr b => exact (t.low.vector (t.right.data b)).trans big
  have aligned (k : α ⊕ β) (_ : k ∈ Finset.univ) :
      Aligned g.N (u.s.A (F k) (u.query X)) J μ := by
    refine ⟨‖R‖,?_,?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ pj).mp low
    rw [gn,← Frame.dir_eq pr]
    cases k with
    | inl a =>
      exact (t.left.residual t.low a).trans
        ((le_add_of_nonneg_right ((norm_nonneg _).trans gap)).trans fine)
    | inr b => exact (t.right.close t.low b ((norm_sub_rev _ _).le.trans gap)).trans fine
  suffices ∃ p : α ⊕ β → ℝ, InjOn p (Finset.univ : Finset (α ⊕ β)) ∧
      NoAlternation (Link V l m) Finset.univ p by simpa using this
  refine budget.order wins.join v (by linarith only [big]) (by rw [one_smul])
    (by rw [norm_zero];exact pj.le) dir u.s.unit v ge.ge bv aligned ?_ ?_ cuts
    (by simpa using many) wins.active
  · intro k _ y _ ne
    change (F k).foot _ ≠ (F y).foot _
    rw [eq,eq]
    exact shifted_skew u X (t.proper.skew k y ne)
  · intro k _ y _ ne
    change -1 < inner ℝ (F k).u (F y).u ∧ inner ℝ (F k).u (F y).u < 1
    rw [eq,eq]
    exact t.proper.angles k y ne

end Voronoi.Exponent.Tall
