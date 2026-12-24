import Voronoi.Columns.Division

/-!
# Splitting into equally sized groups
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

theorem three_parts {U V W : Finset α} (e : ∀ i < t, F (d+i) ⊆ U ∪ V ∪ W) :
    mass t (fun i => F (d+i)) ≤
      mass t (part F d U) + mass t (part F d V) + mass t (part F d W) := by
  unfold mass
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have v : F (d+i) ⊆ part F d U i ∪ part F d V i ∪ part F d W i := by
    intro a m
    rcases mem_union.mp (e i (mem_range.mp hi) m) with l|l
    · rcases mem_union.mp l with l|l
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨m,l⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨m,l⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨m,l⟩)
  exact (card_le_card v).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem group_cost (f : Covers (b*t) S F) (g : Marked (s+1) (b*t) S F)
    (lo : Budget (s+1) t A p) (hi : Budget s t B q) (hk : k < b) :
    let G := merge t F
    let T := shared b S G
    mass t (fun i => F (k*t+i)) ≤
      A*(alone T G k).card + 2*B*(common T G k).card + t*(p+2*q) := by
  intro G T
  have bound := left_end hk t
  have sub : G k ⊆ S := f.merge k hk
  have v := lo _ _ (covered _ _ _ _) (g.inside
    (show alone T G k ⊆ S from sdiff_subset.trans sub) bound)
  have pay (U : Finset α) (e : U ⊆ common T G k)
      (u : Marked s t U (part F (k*t) U)) :
      mass t (part F (k*t) U) ≤ B*(common T G k).card + t*q :=
    (hi _ _ (covered _ _ _ _) u).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card e)) _)
  have w := pay _ (left_sub f.merge hk) (by
    apply g.shorter ((filter_subset _ _).trans sub) bound
    intro a ha c hc
    obtain ⟨i,li,u⟩ := left_hit ha
    obtain ⟨j,lj,w⟩ := left_hit hc
    exact ⟨i,by omega,u,j,by omega,w,.inl ⟨li,lj⟩⟩)
  have y := pay _ (right_sub (k:=k) f.merge) (by
    apply g.shorter ((filter_subset _ _).trans sub) bound
    intro a ha c hc
    obtain ⟨i,li,ui,u⟩ := right_hit ha
    obtain ⟨j,lj,uj,w⟩ := right_hit hc
    exact ⟨i,li,u,j,lj,w,.inr ⟨ui,uj⟩⟩)
  have e (i) (l : i < t) : F (k*t+i) ⊆ alone T G k ∪ left b G k ∪ right b G k :=
    fun _ m => divide (in_group l m)
  exact ((three_parts e).trans (Nat.add_le_add (Nat.add_le_add v w) y)).trans_eq (by ring)

theorem split {C w z : ℕ}
    (lo : Budget (s+1) t A p) (hi : Budget s t B q) (out : Budget (s+1) b C w)
    (c : 2*B*C ≤ A) (w' : 2*B*w ≤ t*z) : Budget (s+1) (b*t) A (p+2*q+z) := by
  intro α S F f g
  let G := merge t F
  let T := shared b S G
  have v := private_cost f.merge
  have u := shared_cost g.merge out
  have first : mass (b*t) F ≤ A*mass b (alone T G) + 2*B*mass b (common T G) +
      b*(t*(p+2*q)) := by
    rw [mass_groups]
    refine (sum_le_sum (s:=range b) (fun k hk =>
      group_cost f g lo hi (mem_range.mp hk))).trans_eq ?_
    simp only [mass,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul,G,T]
    ring
  have next : 2*B*mass b (common T G) ≤ A*T.card + b*(t*z) := by
    refine (Nat.mul_le_mul_left (2*B) u).trans ?_
    rw [mul_add,← mul_assoc,mul_left_comm _ b]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ c) (Nat.mul_le_mul_left _ w')
  refine (first.trans (Nat.add_le_add_right (Nat.add_le_add_left next _) _)).trans ?_
  calc
    _ = A*(mass b (alone T G) + T.card) + b*t*(p+2*q+z) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ v) _

end
end Voronoi.Columns
