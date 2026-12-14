import Voronoi.Germ.Record

/-!
# The failure of a two-color test has a bounded witness
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {P A W : Finset α}

theorem three (t : x ∈ ties L S) (d : Separate L S x) (m : S.card ≤ 3)
    (a : i ∈ S) (b : j ∈ S) (ne : i ≠ j) : Exposed L S x i j := by
  by_cases n : S.card = 3
  · have h : Triple L S x := ⟨n,t,d⟩
    obtain ⟨v,f⟩ := h.regular (fun l => if l = i ∨ l = j then 1 else 0)
    have e := f i a j b
    rw [inner_sub_left,real_inner_comm v _,real_inner_comm v _] at e
    simp only [eq_self,or_true,true_or,if_true,sub_self] at e
    refine ⟨v,sub_eq_zero.mp e,?_⟩
    intro l ml li lj
    have g := f l ml i a
    rw [inner_sub_left,real_inner_comm v _,real_inner_comm v _] at g
    simp [li,lj] at g
    linarith only [g]
  · refine ⟨0,by simp,?_⟩
    intro l ml li lj
    have u := Finset.card_le_card (triple_sub ml a b)
    rw [triple_card li lj ne] at u
    omega

/-- A witness using four or fewer labels of the test. -/
def Defect (L : α → Site R3) (S : Finset α) (x : R3) :=
  ¬ Separate L S x ∨
    ∃ U ⊆ S, U.card = 4 ∧ x ∈ ties L U ∧ Isolated (ties L U) x

variable [Fintype α]

theorem Group.extra (g : Group L (winners L x) P x)
    (sel : V ∩ (winners L x \ P) = {i}) (s : S ⊆ V ∩ winners L x)
    (a : i ∈ S) (b : j ∈ S) (ne : i ≠ j) :
    Exposed L S x i j ∨ Defect L S x := by
  have t := (exact_winners L x).tied
  have u := sub_ties t (s.trans inter_subset_right)
  have mi : i ∈ V ∩ (winners L x \ P) := by rw [sel]; simp
  obtain ⟨w,d⟩ := mem_sdiff.mp (mem_inter.mp mi).2
  by_cases ok : Separate L S x
  · by_cases n : S.card ≤ 3
    · exact .inl (three u ok n a b ne)
    have m := card_erase_of_mem a
    obtain ⟨U,p,c⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (S.erase i).card)
    have r := p.trans (erase_subset _ _)
    have out : i ∉ U := fun l => (mem_erase.mp (p l)).1 rfl
    have sub : U ⊆ P := by
      intro k mk
      by_contra v
      obtain ⟨e,h⟩ := mem_inter.mp (s (r mk))
      have l : k ∈ V ∩ (winners L x \ P) := mem_inter.mpr ⟨e,mem_sdiff.mpr ⟨h,v⟩⟩
      rw [sel,Finset.mem_singleton] at l
      exact out (l ▸ mk)
    have y : Triple L U x := ⟨c,sub_ties u r,ok.mono r⟩
    have f := Finset.insert_subset a r
    exact .inr (.inr ⟨insert i U,f,by rw [card_insert_of_notMem out,c],sub_ties u f,
      g.isolated y sub w d⟩)
  · exact .inr (.inl ok)

omit [Fintype α] in
theorem exposed_swap (h : Exposed L S x i j) : Exposed L S x j i := by
  obtain ⟨w,e,f⟩ := h
  exact ⟨w,e.symm,fun l m a b => (f l m b a).trans_eq e⟩

theorem Record.test (h : Record L V x W) (s : S ⊆ V ∩ winners L x)
    (a : i ∈ S) (b : j ∈ S) (ne : i ≠ j) (u : i ∈ W) (v : j ∈ W)
    (two : ∀ l ∈ S, l ∈ W → l = i ∨ l = j) :
    Exposed L S x i j ∨ Defect L S x := by
  obtain ⟨P,k,U,g,_,sel,rfl,_,m,_,r⟩ := h.data
  rcases mem_insert.mp u with eq|u
  · subst k
    exact g.extra sel s a b ne
  rcases mem_insert.mp v with eq|v
  · subst k
    exact (g.extra sel s b a ne.symm).imp_left exposed_swap
  left
  refine r i u j v ne S ?_ (fun _ q l => two _ q (mem_insert_of_mem l))
  intro l ml
  obtain ⟨p,q⟩ := mem_inter.mp (s ml)
  refine mem_inter.mpr ⟨p,?_⟩
  by_contra d
  have e : l ∈ V ∩ (winners L x \ P) := mem_inter.mpr ⟨p,mem_sdiff.mpr ⟨q,d⟩⟩
  rw [sel,Finset.mem_singleton] at e
  rcases two _ ml (mem_insert.mpr (.inl e)) with rfl|rfl
  · exact d (mem_inter.mp (m u)).2
  · exact d (mem_inter.mp (m v)).2

end
end Voronoi.Germ
