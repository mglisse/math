import Voronoi.Exponent.Packing

/-!
# A spatial child with an empty shell

Minimize diameter over all ℓ-element subsets. Around any member
of a minimizing subset use M+1 disjoint half-open shells. Removing
all points up to the first empty shell leaves a positive gap.
-/

namespace Voronoi.Exponent.Spatial

open Finset
open scoped Classical

variable {E : Type*} [MetricSpace E] {S T : Finset E}
variable {ℓ M : ℕ} {a : ℝ}

theorem empty_shell (S : Finset E) (x : E) (size : S.card ≤ M) (pa : 0 < a) :
    ∃ r : ℝ, a ≤ r ∧ r ≤ 2*a ∧ ∀ y ∈ S, r < dist y x → r+a/(M+1:ℝ) < dist y x := by
  let d := a/(M+1:ℝ)
  let r (i : ℕ) := a+i*d
  have pd : 0 < d := by unfold d; positivity
  have big : ((M:ℝ)+1)*d = a := mul_div_cancel₀ _ (by positivity)
  have bd (i : ℕ) (hi : i ∈ range (M+1)) : a ≤ r i ∧ r i ≤ 2*a := by
    have low : (i:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨le_add_of_nonneg_right (by positivity),
      by unfold r; linarith only [mul_le_mul_of_nonneg_right low pd.le,big,pd]⟩
  have grow (i j : ℕ) (le : i < j) : r i + d ≤ r j := by
    have e : (i:ℝ)+1 ≤ j := by exact_mod_cast le
    unfold r
    linarith only [mul_le_mul_of_nonneg_right e pd.le]
  by_contra! h
  have some (i : ℕ) (hi : i ∈ range (M+1)) :
      ∃ y ∈ S, r i < dist y x ∧ dist y x ≤ r i+d :=
    h (r i) (bd _ hi).1 (bd _ hi).2
  choose f mem lower upper using fun i : ↥(range (M+1)) => some i.val i.property
  have hit := fun i => And.intro (lower i) (upper i)
  have inj : Function.Injective f := by
    intro i j eq
    have v := hit i
    rw [eq] at v
    exact Subtype.ext (le_antisymm
      (le_of_not_gt fun p => by linarith only [grow _ _ p,v.1,(hit j).2])
      (le_of_not_gt fun p => by linarith only [grow _ _ p,v.2,(hit j).1]))
  let g : ↥(range (M+1)) → ↥S := fun i => ⟨f i,mem i⟩
  have fail := Fintype.card_le_of_injective g
    (fun _ _ h => inj (congrArg Subtype.val h))
  simp only [Fintype.card_coe,card_range] at fail
  omega

structure Child (S T : Finset E) (ℓ M : ℕ) : Prop where
  sub : T ⊆ S
  count : ℓ ≤ T.card
  pos : 0 < width T
  spaced : Spaced S ℓ (width T)
  gap : ∀ x ∈ T, ∀ y ∈ S, y ∉ T → width T < 4*((M:ℝ)+1)*dist x y

theorem child_exists (pl : 1 < ℓ) (count : ℓ ≤ S.card) (size : S.card ≤ M) :
    ∃ T : Finset E, Child S T ℓ M := by
  obtain ⟨U,hu,minimal⟩ := exists_min_image (S.powersetCard ℓ) width
    (powersetCard_nonempty.mpr count)
  obtain ⟨us,uc⟩ := mem_powersetCard.mp hu
  have pa := positive (show 1 < U.card by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨r,lo,hi,g⟩ := empty_shell S x size pa
  let T := S.filter fun y => dist y x ≤ r
  have ut : U ⊆ T := fun y hy => mem_filter.mpr ⟨us hy,(dist_le hy hx).trans lo⟩
  have up : width T ≤ 4*width U := by
    refine width_le (by positivity) ?_
    intro y hy z hz
    linarith only [dist_triangle_right y z x,(mem_filter.mp hy).2,(mem_filter.mp hz).2,hi]
  refine ⟨T,filter_subset _ _,uc.ge.trans (card_le_card ut),pa.trans_le (monotone ut),?_,?_⟩
  · intro V vs vc
    exact up.trans (mul_le_mul_of_nonneg_left (minimal V (mem_powersetCard.mpr ⟨vs,vc⟩))
      (by norm_num))
  · intro y hy z hz out
    have h : r < dist z x := lt_of_not_ge fun f => out (mem_filter.mpr ⟨hz,f⟩)
    have b : width U/((M:ℝ)+1) < dist y z := by
      linarith only [g z hz h,dist_triangle z y x,dist_comm z y,(mem_filter.mp hy).2]
    linarith only [up,(div_lt_iff₀ (by positivity)).mp b]

theorem Child.upper {D : ℕ} (p : Packing E 1 D) (pl : 0 < ℓ) (c : Child S T ℓ M) :
    T.card ≤ D*ℓ := by
  obtain ⟨x,hx⟩ := card_pos.mp (pl.trans_le c.count)
  exact p ℓ _ c.pos x T (fun y hy => (dist_le hy hx).trans_eq (one_mul _).symm)
    (fun U sub => c.spaced U (sub.trans c.sub))

end Voronoi.Exponent.Spatial
