import Voronoi.Arbitrary.Charges

/-!
# Strict singleton features meet intervals on their own lines
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem not_strict (p : (L i).foot x = x) (q : ¬ Exact L {i} x) :
    ∃ j, j ≠ i ∧ (L j).foot x = x := by
  by_contra! h
  apply q
  apply Exact.of_ties (singleton_nonempty i)
  · intro j hj k hk
    rw [mem_singleton.mp hj,mem_singleton.mp hk]
  · intro j hj k hk
    rw [mem_singleton.mp hj]
    exact lt_of_le_of_ne (on_wins p _) (fun e => h k (fun b => hk (mem_singleton.mpr b))
      (on_of_tie p e.symm))

theorem strict_foot (q : Exact L {i} x) : Exact L {i} ((L i).foot x) := by
  by_contra b
  obtain ⟨j,ne,h⟩ := not_strict (foot_self (L i) x) b
  have g := (L j).closest x ((L j).station ((L i).foot x))
  rw [← Site.foot,h,Site.distance] at g
  have u := q.strict (mem_singleton_self i) (fun m => ne (mem_singleton.mp m))
  change ‖x‖^2 - 2*(L j).score x ≤ ‖(L i).residual x‖^2 at g
  linarith only [g,(L i).distance x,u]

variable [Fintype α]

theorem cuts (d : Distinct L) (i : α) :
    ∃ W : Finset ℝ, W.card + 1 ≤ Fintype.card α ∧
      ∀ t, t ∈ W ↔ ¬ Exact L {i} ((L i).atStation t) := by
  let V := (Finset.univ : Finset α).erase i
  let blocked (t : ℝ) := ¬ Exact L {i} ((L i).atStation t)
  have f (A : Finset ℝ) (s : (A : Set ℝ) ⊆ {t | blocked t}) : A.card ≤ V.card := by
    refine pay_one (P:=fun t j => (L j).foot ((L i).atStation t) = (L i).atStation t) ?_ ?_
    · intro t m
      obtain ⟨j,e,h⟩ := not_strict (foot_at _ _) (s m)
      exact ⟨j,mem_erase.mpr ⟨e,mem_univ _⟩,h⟩
    · intro t _ u _ j hj a b
      have angle := d j i (mem_erase.mp hj).1 _ (a.trans (foot_at _ _).symm)
      have e := shared_unique angle a (foot_at _ _) b (foot_at _ _)
      simpa only [Site.station_at] using congrArg (L i).station e
  have r := finite_by_card f
  refine ⟨r.toFinset,?_,fun t => r.mem_toFinset⟩
  have e := f _ r.coe_toFinset.subset
  have a : V.card + 1 = Fintype.card α := by
    rw [show V = Finset.univ.erase i from rfl,card_erase_add_one (mem_univ _),card_univ]
  exact (Nat.succ_le_succ e).trans_eq a

namespace Cell

variable {C D : Cell L} {A : Finset (Cell L)} {W : Finset ℝ}

omit [Fintype α] in
theorem axis_point (h : C.labels = {i}) : (L i).foot C.rep ∈ C.part := by
  have w : Exact L {i} C.rep := h ▸ C.win
  let v := (L i).foot C.rep - C.rep
  have o : Normal L C.labels v := by
    rw [h]
    intro j hj
    rw [mem_singleton.mp hj,show v = -((L i).residual C.rep) from (neg_sub _ _).symm,
      inner_neg_right,(L i).residual_orth,neg_zero]
  have e : C.rep+v = (L i).foot C.rep := add_sub_cancel _ _
  have g : Exact L C.labels (C.rep+v) := by rw [h,e]; exact strict_foot w
  exact e ▸ translate_member C.inside (by rw [h]; exact singleton_nonempty _) o g

omit [Fintype α] in
theorem axis_join (a : C.labels = {i}) (b : D.labels = {i})
    (cuts : ∀ t, t ∈ W ↔ ¬ Exact L {i} ((L i).atStation t))
    (l : (L i).station C.rep ≤ (L i).station D.rep)
    (e : (W.filter (· ≤ (L i).station C.rep)).card =
         (W.filter (· ≤ (L i).station D.rep)).card) : C = D := by
  let t := (L i).station C.rep
  let u := (L i).station D.rep
  let f := (L i).atStation
  have c : Continuous f := by unfold f Site.atStation; fun_prop
  have eq : W.filter (· ≤ t) = W.filter (· ≤ u) :=
    Finset.eq_of_subset_of_card_le (fun _ x => mem_filter.mpr ⟨(mem_filter.mp x).1,
      (mem_filter.mp x).2.trans l⟩) e.ge
  have q : Exact L {i} (f t) := by rw [← a]; exact C.exact_at (axis_point a)
  have g (v : ℝ) (m : v ∈ Set.Icc t u) : Exact L C.labels (f v) := by
    rw [a]
    by_contra n
    have j := (cuts v).mpr n
    have z : v ∈ W.filter (· ≤ t) := eq.symm ▸ mem_filter.mpr ⟨j,m.2⟩
    have vt := le_antisymm (mem_filter.mp z).2 m.1
    exact n (vt.symm ▸ q)
  have h := C.move (axis_point a) (isPreconnected_Icc.image f c.continuousOn)
    (Set.mem_image_of_mem f (Set.left_mem_Icc.mpr l)) (by
      rintro _ ⟨v,m,rfl⟩; exact g v m)
  exact common (h (Set.mem_image_of_mem f (Set.right_mem_Icc.mpr l))) (axis_point b)

theorem one_axis (d : Distinct L) (h : ∀ C ∈ A, C.labels = {i}) : A.card ≤ Fintype.card α := by
  obtain ⟨W,l,q⟩ := cuts d i
  let code (C : Cell L) := (W.filter (· ≤ (L i).station C.rep)).card
  have sub : Set.MapsTo code (A : Set (Cell L)) (Finset.range (W.card+1)) :=
    fun C _ => mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
  have g : Set.InjOn code (A : Set (Cell L)) := by
    intro C hc D hd e
    rcases le_total ((L i).station C.rep) ((L i).station D.rep) with u|u
    · exact axis_join (h C hc) (h D hd) q u e
    · exact (axis_join (h D hd) (h C hc) q u e.symm).symm
  have u := Finset.card_le_card_of_injOn _ sub g
  rw [card_range] at u
  exact u.trans l

def sole (C : Cell L) (i : α) := C.labels = {i}

theorem singletons (d : Distinct L) (h : ∀ C ∈ A, C.labels.card = 1) :
    A.card ≤ (Fintype.card α)^2 := by
  rw [sq,← card_univ]
  apply pay_flat (P:=Cell.sole)
  · intro C m
    obtain ⟨i,e⟩ := card_eq_one.mp (h C m)
    exact ⟨_,mem_univ _,e⟩
  · intro i _
    rw [card_univ]
    apply one_axis (i:=i) d
    intro C hc
    exact (mem_filter.mp hc).2

end Cell

end Voronoi.Arbitrary
