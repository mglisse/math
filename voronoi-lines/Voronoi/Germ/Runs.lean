import Voronoi.Arbitrary.Counting

/-!
# Disjoint runs of three in a list with some entries forbidden
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {f : α → ℝ} {D : Finset (Finset α)}

theorem lowest (f : α → ℝ) (m : n ≤ T.card) :
    ∃ U ⊆ T, U.card = n ∧ ∀ i ∈ U, ∀ j ∈ T \ U, f i ≤ f j := by
  induction n generalizing T with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨k,mk,l⟩ := T.exists_min_image f (card_pos.mp (by omega))
    have r := card_erase_of_mem mk
    obtain ⟨U,u,p,g⟩ := ih (T:=T.erase k) (by omega)
    have d : k ∉ U := fun e => (mem_erase.mp (u e)).1 rfl
    refine ⟨insert k U,insert_subset mk (u.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem d,p],?_⟩
    intro i mi j mj
    obtain ⟨a,b⟩ := mem_sdiff.mp mj
    rcases mem_insert.mp mi with rfl|e
    · exact l _ a
    · simp only [Finset.mem_insert,not_or] at b
      exact g i e j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨b.1,a⟩,b.2⟩)

def Block (T S : Finset α) (f : α → ℝ) (U : Finset α) :=
  U.card = 3 ∧ U ⊆ T ∧ Disjoint U S ∧ ∀ j ∈ T \ U,
    (∀ i ∈ U, f j ≤ f i) ∨ ∀ i ∈ U, f i ≤ f j

structure Runs (T S : Finset α) (f : α → ℝ) (D : Finset (Finset α)) : Prop where
  blocks : ∀ U ∈ D, Block T S f U
  apart : ∀ U ∈ D, ∀ V ∈ D, ∀ i ∈ U, i ∈ V → U = V
  size : T.card ≤ 3*D.card + 3*(T ∩ S).card + 2

theorem runs (T S : Finset α) (f : α → ℝ) : ∃ D, Runs T S f D := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases large : 3 ≤ T.card
    · obtain ⟨U,s,m,g⟩ := lowest f large
      let R := T \ U
      have sub : R ⊂ T := Finset.ssubset_iff_of_subset sdiff_subset |>.mpr (by
        obtain ⟨i,mi⟩ := card_pos.mp (by omega : 0 < U.card)
        exact ⟨i,s mi,fun a => (mem_sdiff.mp a).2 mi⟩)
      have add : R.card + U.card = T.card := card_sdiff_add_card_eq_card s
      obtain ⟨D,a⟩ := ih R sub
      have b (V) (mv : V ∈ D) : Block T S f V := by
        obtain ⟨n,c,d,h⟩ := a.blocks V mv
        refine ⟨n,c.trans sub.1,d,?_⟩
        intro j mj
        obtain ⟨l,r⟩ := mem_sdiff.mp mj
        by_cases k : j ∈ U
        · exact .inl fun i e => g _ k _ (c e)
        · exact h _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨l,k⟩,r⟩)
      have u : R ∩ S ⊆ T ∩ S := Finset.inter_subset_inter sub.1 (Finset.Subset.refl _)
      have q := a.size
      by_cases good : Disjoint U S
      · have out (V) (mv : V ∈ D) (i) (mi : i ∈ V) : i ∉ U :=
          (mem_sdiff.mp ((a.blocks V mv).2.1 mi)).2
        have ne : U ∉ D := by
          obtain ⟨i,mi⟩ := card_pos.mp (by omega : 0 < U.card)
          exact fun e => out _ e _ mi mi
        refine ⟨insert U D,?_,?_,?_⟩
        · intro V mv
          rcases mem_insert.mp mv with rfl|d
          · exact ⟨m,s,good,fun _ e => .inr fun _ l => g _ l _ e⟩
          · exact b _ d
        · intro V mv W mw i mi mj
          rcases mem_insert.mp mv with rfl|l <;> rcases mem_insert.mp mw with rfl|r
          · rfl
          · exact (out _ r _ mj mi).elim
          · exact (out _ l _ mi mj).elim
          · exact a.apart _ l _ r _ mi mj
        · rw [card_insert_of_notMem ne]
          have bound := Finset.card_le_card u
          omega
      · obtain ⟨i,mi,hi⟩ := Finset.not_disjoint_iff.mp good
        have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset u).mpr
          ⟨i,mem_inter.mpr ⟨s mi,hi⟩,fun e => (mem_sdiff.mp (mem_inter.mp e).1).2 mi⟩)
        exact ⟨D,b,a.apart,by omega⟩
    · exact ⟨∅,by simp,by simp,by omega⟩

end
end Voronoi.Germ
