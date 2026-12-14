import Voronoi.Exponent.Sparse

/-!
# Splitting an arbitrary collection of tournaments
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {S : Finset α} {U W : Finset ι}
variable {P : ι → α → α → Prop} {x y z : α}

/-- We only need one successful orientation of every comparison at each
layer. No compatibility between different layers is imposed. -/
structure Tournament (P : ι → α → α → Prop) : Prop where
  diff : ∀ i x y, P i x y → x ≠ y
  reverse : ∀ i x y, x ≠ y → (P i x y ↔ ¬ P i y x)

namespace Tournament

theorem flip (a : Tournament P) (i : ι) (ne : x ≠ y) (u : ¬ P i x y) : P i y x :=
  (a.reverse i y x ne.symm).mpr u

theorem between (a : Tournament P) (i : ι) (e : x ≠ y) (f : x ≠ z) (g : y ≠ z) :
    (P i x y ∧ P i y z) ∨ (P i x z ∧ P i z y) ∨ (P i y x ∧ P i x z) ∨
    (P i y z ∧ P i z x) ∨ (P i z x ∧ P i x y) ∨ (P i z y ∧ P i y x) := by
  by_cases xy : P i x y
  · by_cases yz : P i y z
    · exact .inl ⟨xy,yz⟩
    by_cases xz : P i x z
    · exact .inr (.inl ⟨xz,a.flip i g yz⟩)
    exact .inr (.inr (.inr (.inr (.inl ⟨a.flip i f xz,xy⟩))))
  · by_cases xz : P i x z
    · exact .inr (.inr (.inl ⟨a.flip i e xy,xz⟩))
    by_cases yz : P i y z
    · exact .inr (.inr (.inr (.inl ⟨yz,a.flip i f xz⟩)))
    exact .inr (.inr (.inr (.inr (.inr ⟨a.flip i g yz,a.flip i e xy⟩))))

theorem six (W : Finset ι) (t : Tournament P) (e : x ≠ y) (f : x ≠ z) (g : y ≠ z)
    (Q : α → α → α → Prop) (q : Q x y z) (a : ∀ r s t, Q r s t → Q r t s)
    (c : ∀ r s t, Q r s t → Q s r t) :
    ∃ r s t, Q r s t ∧ ∃ U ⊆ W, W.card ≤ 6*U.card ∧ ∀ i ∈ U, P i r s ∧ P i s t := by
  let L : Finset (α × α × α) := {(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)}
  let F (u : α × α × α) := W.filter fun i => P i u.1 u.2.1 ∧ P i u.2.1 u.2.2
  have le : L.card ≤ 6 := by
    unfold L
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
          (by simp)) _)) _)) _)) _)
  have ok : ∀ u ∈ L, Q u.1 u.2.1 u.2.2 := by
    intro u hu
    simp only [L,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact q
    · exact a _ _ _ q
    · exact c _ _ _ q
    · exact a _ _ _ (c _ _ _ q)
    · exact c _ _ _ (a _ _ _ q)
    · exact a _ _ _ (c _ _ _ (a _ _ _ q))
  have sub : W ⊆ L.biUnion F := by
    intro i hi
    rcases t.between i e f g with h|h|h|h|h|h
    · exact mem_biUnion.mpr ⟨(x,y,z),by simp [L],mem_filter.mpr ⟨hi,h⟩⟩
    · exact mem_biUnion.mpr ⟨(x,z,y),by simp [L],mem_filter.mpr ⟨hi,h⟩⟩
    · exact mem_biUnion.mpr ⟨(y,x,z),by simp [L],mem_filter.mpr ⟨hi,h⟩⟩
    · exact mem_biUnion.mpr ⟨(y,z,x),by simp [L],mem_filter.mpr ⟨hi,h⟩⟩
    · exact mem_biUnion.mpr ⟨(z,x,y),by simp [L],mem_filter.mpr ⟨hi,h⟩⟩
    · exact mem_biUnion.mpr ⟨(z,y,x),by simp [L],mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨u,hu,top⟩ := L.exists_max_image (fun u => (F u).card) ⟨(x,y,z),by simp [L]⟩
  exact ⟨_,_,_,ok u hu,F u,filter_subset _ _,(card_le_card sub).trans
    ((Storage.union_card_le _ _ top).trans (Nat.mul_le_mul_right _ le)),
    fun _ hi => (mem_filter.mp hi).2⟩

/-- At each vertex put at most r other objects on a list to avoid.
Almost the entire collection avoids a suitable vertex in both directions. -/
theorem remove_one (bad : α → α → Prop) (S : Finset α)
    (ne : S.Nonempty) (few : ∀ x ∈ S, (S.filter (bad x)).card ≤ r) :
    ∃ x ∈ S, ∃ T ⊆ S, S.card ≤ T.card + 2*r ∧ ∀ y ∈ T, ¬bad x y ∧ ¬bad y x := by
  let B (y : α) := S.filter fun x => bad x y
  have eq : ∑ y ∈ S, (B y).card = ∑ x ∈ S, (S.filter (bad x)).card := by
    simp only [B,card_filter]
    rw [sum_comm]
  obtain ⟨x,hx,bot⟩ := S.exists_min_image (fun x => (B x).card) ne
  have le : (B x).card ≤ r := by
    have e := (sum_le_sum bot).trans (eq.le.trans (sum_le_sum few))
    simp only [sum_const,smul_eq_mul] at e
    exact Nat.le_of_mul_le_mul_left e (card_pos.mpr ne)
  refine ⟨x,hx,S \ ((S.filter (bad x)) ∪ B x),sdiff_subset,?_,?_⟩
  · have u := card_union_le (S.filter (bad x)) (B x)
    rw [card_sdiff]
    have v := card_le_card (show (S.filter (bad x) ∪ B x) ∩ S ⊆ S.filter (bad x) ∪ B x from inter_subset_left)
    have w := few x hx
    omega
  · intro y hy
    obtain ⟨mem,not⟩ := mem_sdiff.mp hy
    exact ⟨fun h => not (mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)),
      fun h => not (mem_union_right _ (mem_filter.mpr ⟨mem,h⟩))⟩

def shrink (b : ℕ) := 16*2^b

theorem shrink_pos (b : ℕ) : 0 < shrink b := by unfold shrink; positivity

noncomputable def word (P : ι → α → α → Prop) (W : Finset ι) (x y : α) :=
  W.filter fun i => P i x y

noncomputable def group (S : Finset α) (P : ι → α → α → Prop) (W : Finset ι) (x y : α) :=
  S.filter fun z => z ≠ x ∧ word P W x z = word P W x y

def rare (S : Finset α) (P : ι → α → α → Prop) (W : Finset ι) (b : ℕ) (x y : α) :=
  x = y ∨ shrink b * (group S P W x y).card ≤ S.card

theorem rare_few (S : Finset α) (P : ι → α → α → Prop)
    (hc : W.card ≤ b) (x : α) : (S.filter (rare S P W b x)).card ≤ S.card / 16 + 1 := by
  let F (u : Finset ι) := S.filter fun z => z ≠ x ∧ word P W x z = u ∧
    shrink b * (group S P W x z).card ≤ S.card
  have sub : S.filter (rare S P W b x) ⊆ insert x (W.powerset.biUnion F) := by
    intro y hy
    obtain ⟨mem,hr⟩ := mem_filter.mp hy
    by_cases eq : x = y
    · exact mem_insert.mpr (.inl eq.symm)
    · exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨word P W x y,
        mem_powerset.mpr (filter_subset _ _),mem_filter.mpr ⟨mem,Ne.symm eq,rfl,hr.resolve_left eq⟩⟩))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ _))
  apply (Storage.union_card_le W.powerset F (B:=S.card / shrink b) ?_).trans
  · rw [card_powerset,Nat.le_div_iff_mul_le (by decide : 0 < 16)]
    have l := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    exact ((Nat.mul_le_mul_right 16 (Nat.mul_le_mul_right _ l)).trans
      ((by rw [shrink]; ring : 2^b*(S.card / shrink b)*16 = S.card / shrink b * shrink b).le.trans
        (Nat.div_mul_le_self _ _)))
  · intro u _
    by_cases ne : (F u).Nonempty
    · obtain ⟨y,hy⟩ := ne
      obtain ⟨_,_,eq,le⟩ := mem_filter.mp hy
      have c : F u ⊆ group S P W x y := by
        intro z hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2.1.trans eq.symm⟩
      exact (card_le_card c).trans ((Nat.le_div_iff_mul_le (shrink_pos _)).mpr
        (by rwa [mul_comm]))
    · simp [not_nonempty_iff_eq_empty.mp ne]


theorem split (a : Tournament P) (size : 16 ≤ S.card) (hc : W.card ≤ b) :
    ∃ x ∈ S, ∃ U ⊆ W, W.card ≤ 6*U.card ∧
      ∃ L ⊆ S, ∃ R ⊆ S, S.card < shrink b * L.card ∧ S.card < shrink b * R.card ∧
        (∀ y ∈ L, ∀ i ∈ U, P i y x) ∧ (∀ y ∈ R, ∀ i ∈ U, P i x y) := by
  let B := rare S P W b
  let r := S.card / 16 + 1
  have few (T : Finset α) (sub : T ⊆ S) (x : α) (_ : x ∈ T) :
      (T.filter (B x)).card ≤ r :=
    (card_le_card (filter_subset_filter _ sub)).trans (rare_few S P hc _)
  obtain ⟨p,hp,T,st,ct,np⟩ :=
    remove_one B S (card_pos.mp (by omega)) (few S Subset.rfl)
  obtain ⟨d,hd,Z,sz,cz,nd⟩ :=
    remove_one B T (card_pos.mp (by unfold r at ct; omega)) (few T st)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < Z.card by unfold r at ct cz; omega)
  let A (x y : α) := ¬B x y ∧ ¬B y x
  let Q (x y z : α) := x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ A x y ∧ A x z ∧ A y z
  obtain ⟨u,v,w,h,U,sub,ct,ord⟩ := six W a
    (fun e => (np d hd).1 (.inl e)) (fun e => (np l (sz hl)).1 (.inl e))
    (fun e => (nd l hl).1 (.inl e)) Q
    ⟨hp,st hd,st (sz hl),np d hd,np l (sz hl),nd l hl⟩
    (fun _ _ _ ⟨i,j,k,p,q,s⟩ => ⟨i,k,j,q,p,s.symm⟩)
    (fun _ _ _ ⟨i,j,k,p,q,s⟩ => ⟨j,i,k,p.symm,s,q⟩)
  refine ⟨v,h.2.1,U,sub,ct,group S P W v u,filter_subset _ _,group S P W v w,
    filter_subset _ _,lt_of_not_ge (fun z => h.2.2.2.1.2 (.inr z)),
    lt_of_not_ge (fun z => h.2.2.2.2.2.1 (.inr z)),?_,?_⟩
  · intro y hy i hi
    obtain ⟨_,ne,eq⟩ := mem_filter.mp hy
    refine a.flip i (Ne.symm ne) fun ny => ?_
    have h : i ∈ word P W v y := mem_filter.mpr ⟨sub hi,ny⟩
    rw [eq] at h
    exact (a.reverse i _ _ (a.diff _ _ _ (ord _ hi).1)).mp (ord _ hi).1 (mem_filter.mp h).2
  · intro y hy i hi
    obtain ⟨_,_,eq⟩ := mem_filter.mp hy
    have h : i ∈ word P W v w := mem_filter.mpr ⟨sub hi,(ord _ hi).2⟩
    rw [← eq] at h
    exact (mem_filter.mp h).2


end Tournament

end Voronoi.Log
