import Voronoi.Germ.Selection

/-!
# Converting the geometric estimate into the sampling allowance
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {A : Finset R3} {F : R3 → Finset (Finset α)}

theorem appearances [Nonempty α] (h : ∀ x ∈ A, ListAt L V x (F x)) :
    ∑ x ∈ A, (F x).card ≤ (A.biUnion F).card * limit := by
  let D := A.sigma F
  have eq : D.card = ∑ x ∈ A, (F x).card := card_sigma A _
  rw [← eq]
  refine pay_map (f:=Sigma.snd) (fun _ m => mem_biUnion.mpr
      ⟨_,(mem_sigma.mp m).1,(mem_sigma.mp m).2⟩) ?_
  intro W w
  obtain ⟨x,u,t⟩ := mem_biUnion.mp w
  have n := ((h x u).data W t).basic.2.1
  let B := D.filter (fun z => z.2 = W)
  have f : Set.InjOn Sigma.fst (B : Set (Σ _ : R3, Finset α)) := by
    intro a b c e g
    exact Sigma.ext g (heq_of_eq ((mem_filter.mp b).2.trans (mem_filter.mp e).2.symm))
  rw [← card_image_of_injOn f]
  refine Isolated.card_le (limit_good L W n) ?_
  intro y m
  obtain ⟨z,zs,rfl⟩ := mem_image.mp m
  obtain ⟨a,b⟩ := mem_filter.mp zs
  obtain ⟨r,j⟩ := mem_sigma.mp a
  have g := ((h _ r).data W (b ▸ j)).basic
  exact ⟨sub_ties (exact_winners _ _).tied g.2.2.1,g.2.2.2.2⟩

theorem Records.lists (t : Records L G) : ListCost L (256*limit*G) := by
  intro lines V A F h
  let D := A.biUnion F
  have e (W : Finset α) (m : W ∈ D) : W ⊆ V ∧ W.card = 4 := by
    obtain ⟨x,a,b⟩ := mem_biUnion.mp m
    have g := ((h x a).data _ b).basic
    exact ⟨g.1,g.2.1⟩
  by_cases ne : D.Nonempty
  · obtain ⟨W,w⟩ := ne
    have p : 0 < V.card := by
      have q := Finset.card_le_card (e W w).1
      rw [(e W w).2] at q
      omega
    obtain ⟨j,mj⟩ := card_pos.mp p
    haveI : Nonempty α := ⟨j⟩
    let B := D.image (inside V)
    have bd : B.card = D.card :=
      card_image_of_injOn fun U u W w f => inside_inj (e _ u).1 (e _ w).1 f
    have sel (S) (s : S ∈ B) : ∃ x ∈ A, whole S ∈ F x ∧ S.card = 4 := by
      obtain ⟨U,u,rfl⟩ := mem_image.mp s
      obtain ⟨x,a,b⟩ := mem_biUnion.mp u
      rw [whole_inside (e U u).1,inside_card (e U u).1]
      exact ⟨x,a,b,(e U u).2⟩
    choose! X g r size using sel
    obtain ⟨M,sub,many,c,col⟩ := four_colors size
    have a := tested (M:=M) (X:=X) lines h (fun U u => ⟨g _ (sub u),r _ (sub u)⟩) col
    letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    have f : Distinct (sample L V) :=
      fun i j d => lines i j (fun e => d (Subtype.ext e))
    have iso (U) (u : U ∈ M) : Isolated (ties (sample L V) U) (X U) := by
      have q := ((h _ (g _ (sub u))).data _ (r _ (sub u))).basic.2.2.2.2
      filter_upwards [q] with y eq m
      apply eq
      intro i mi j mj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mj
      exact m i hi j hj
    have z := t (β:=↥V) ⟨Subtype.val,Subtype.val_injective⟩
      (by rwa [Fintype.card_coe] : 1 ≤ Fintype.card V) f _ _ _ a iso
    rw [Fintype.card_coe] at z
    refine (appearances h).trans ?_
    change D.card * limit ≤ _
    rw [← bd]
    exact (Nat.mul_le_mul_right _ (many.trans (Nat.mul_le_mul_left 256 z))).trans_eq (by ring)
  · have eq (x) (m : x ∈ A) : F x = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun W w => ne ⟨W,mem_biUnion.mpr ⟨x,m,w⟩⟩
    rw [Finset.sum_eq_zero (fun x m => by rw [eq x m,Finset.card_empty])]
    exact Nat.zero_le _

end
end Voronoi.Germ
