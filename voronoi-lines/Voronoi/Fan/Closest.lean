import Voronoi.Fan.Basic
import Voronoi.Arbitrary.Marks

/-!
# A singleton and its nearest neighbor give an exposed edge
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

/-- For a singleton label, choose a closest foot among the other winners. -/
def Closest (L : α → Site R3) (T : Finset α) (x : R3) (j k : α) :=
  k ∈ T ∧ k ≠ j ∧ ∀ i ∈ T, i ≠ j →
    ‖(L j).foot x - (L k).foot x‖ ≤ ‖(L j).foot x - (L i).foot x‖

theorem closest_exists (m : j ∈ T) (big : 2 ≤ T.card) :
    ∃ k, Closest L T x j k := by
  have n := card_erase_of_mem m
  have ne : (T.erase j).Nonempty := card_pos.mp (by omega)
  obtain ⟨k,d,b⟩ := (T.erase j).exists_min_image (fun i => ‖(L j).foot x - (L i).foot x‖) ne
  exact ⟨k,(mem_erase.mp d).2,(mem_erase.mp d).1,fun i a l => b i (mem_erase.mpr ⟨l,a⟩)⟩

theorem cap (q : x ∈ ties L T) (mi : i ∈ T) (mj : j ∈ T) (mk : k ∈ T) :
    2 * inner ℝ ((L i).foot x - (L j).foot x) (-((L j).residual x + (L k).residual x)) =
      ‖(L j).foot x - (L k).foot x‖^2 - ‖(L j).foot x - (L i).foot x‖^2 -
      ‖(L k).foot x - (L i).foot x‖^2 := by
  have a := (L j).tie_dot (L i) x (q _ mj _ mi)
  have b := (L k).tie_dot (L i) x (q _ mk _ mi)
  have c := (L k).tie_dot (L j) x (q _ mk _ mj)
  rw [norm_sub_rev] at c
  rw [inner_neg_right,inner_add_right]
  rw [inner_sub_left,inner_sub_left]
  rw [inner_sub_left] at a b c
  linarith only [a,b,c]

theorem Closest.exposed (h : Closest L T x j k) (q : x ∈ ties L T)
    (sj : j ∈ singles L T x) (sk : k ∈ singles L T x) (big : 3 ≤ T.card) :
    ∃ v, Edge L T x j k v := by
  obtain ⟨mk,d,f⟩ := h
  obtain ⟨mj,u⟩ := mem_filter.mp sj
  have g := (mem_filter.mp sk).2
  let v := -((L j).residual x + (L k).residual x)
  have strong (i : α) (m : i ∈ T) (ij : i ≠ j) (ik : i ≠ k) :
      inner ℝ ((L i).foot x - (L j).foot x) v < 0 := by
    have r := cap q m mj mk
    have p := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (g _ m ik.symm)))
    have a := pow_le_pow_left₀ (norm_nonneg _) (f i m ij) 2
    unfold v
    linarith only [r,p,a]
  refine ⟨v,mj,mk,g _ mj d,?_,?_,strong⟩
  · have ne : (T \ {j,k}).Nonempty := by
      have b : ({j,k} : Finset α).card = 2 := Finset.card_pair d.symm
      exact card_pos.mp ((Nat.sub_pos_of_lt (by omega : ({j,k}:Finset α).card < T.card)).trans_le
        (le_card_sdiff _ _))
    obtain ⟨i,m⟩ := ne
    obtain ⟨mi,di⟩ := mem_sdiff.mp m
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at di
    intro z
    have a := strong i mi di.1 di.2
    rw [z,inner_zero_right] at a
    exact lt_irrefl _ a
  · have a := cap q mk mj mk
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_eq_zero,false_or] at a
    exact a

end
end Voronoi.Fan
