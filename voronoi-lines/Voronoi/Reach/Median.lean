import Voronoi.Reach.Words

/-!
# One reference at a vertex works throughout a half-list
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {X : Fin b → Scene α h} {o : Scene α h}

def Straight (X : Fin b → Scene α h) :=
  ∀ ⦃i j k⦄, i ≤ j → j ≤ k → ∀ ⦃x y⦄, (X i).r x < (X i).r y →
    (X k).r x < (X k).r y → (X j).r x < (X j).r y

theorem Straight.reindex (p : Straight X) (t : Fin n ↪o Fin b) : Straight (X ∘ t) :=
  fun _ _ _ l r _ _ a c => p (t.monotone l) (t.monotone r) a c

theorem Straight.rev (p : Straight X) : Straight (fun i => (X i).rev) :=
  fun _ _ _ l r _ _ a b => (Scene.rev_lt _).mpr
    (p l r ((Scene.rev_lt _).mp a) ((Scene.rev_lt _).mp b))

def middle (big : 2*n+1 ≤ b) : Fin b := ⟨n,by omega⟩

def half (big : 2*n+1 ≤ b) (d : Bool) : Fin n ↪o Fin b :=
  if d then
    OrderEmbedding.ofStrictMono (fun i : Fin n => (⟨n+1+i.val,by omega⟩ : Fin b))
      (fun i j l => Nat.add_lt_add_left l _)
  else takeFirst (by omega)

theorem lasts (p : Straight X) (big : 2*n+1 ≤ b)
    (lt : (X (middle big)).r x < (X (middle big)).r y) :
    ∃ d, ∀ i, (X (half big d i)).r x < (X (half big d i)).r y := by
  by_cases a : ∀ i, (X (half big false i)).r x < (X (half big false i)).r y
  · exact ⟨false,a⟩
  push Not at a
  obtain ⟨i,g⟩ := a
  refine ⟨true,?_⟩
  intro j
  by_contra! h
  have one : half big false i ≤ middle big := i.isLt.le
  have two : middle big ≤ half big true j := by
    change n ≤ n+1+j.val
    omega
  have ne : y ≠ x := fun e => lt.ne (congrArg _ e.symm)
  exact lt.not_ge (p one two (lt_of_le_of_ne g ((X _).inj.ne ne))
    (lt_of_le_of_ne h ((X _).inj.ne ne))).le

variable [Fintype α] [DecidableEq α]

theorem reference (p : Straight X) (big : 2*n+1 ≤ b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (test : ∀ (R : α → α) (t : Fin n ↪o Fin b) (T : α → α → Prop),
      (∀ ⦃x y⦄, T x y → F x y) → (∀ ⦃x y⦄, T x y →
        F x (R x) ∧ ∀ i, (X (t i)).r y < (X (t i)).r (R x)) →
      Sparse univ T q l) : Sparse univ F q (1+2*l) := by
  let r := (X (middle big)).r
  have pick (x) : ∃ v, ∀ y, F x y → F x v ∧ r y ≤ r v := by
    by_cases h : ∃ y, F x y
    · obtain ⟨y,e⟩ := h
      obtain ⟨v,a,c⟩ := exists_max_image (univ.filter (F x)) r
        ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      exact ⟨v,fun y f => ⟨(mem_filter.mp a).2,c y (mem_filter.mpr ⟨mem_univ _,f⟩)⟩⟩
    · exact ⟨x,fun y e => (h ⟨y,e⟩).elim⟩
  choose R g using pick
  let A (x y) := F x y ∧ y = R x
  let B (x y) := F x y ∧ y ≠ R x
  have a : Sparse univ A q 1 :=
    Sparse.one_end (fun _ _ z => lr z.1) (fun x => {R x}) (by simp) id
      (fun _ _ e => ⟨_,mem_singleton_self _,e.2.symm⟩)
  let H (d : Bool) x y := F x y ∧ ∀ i, (X (half big d i)).r y < (X (half big d i)).r (R x)
  have c : Sparse univ B q (2*l) := by
    refine Sparse.finite H (by simp) ?_ (fun d => test R (half big d) _
      (fun _ _ e => e.1) (fun x y e => ⟨(g x y e.1).1,e.2⟩))
    intro x y e
    have d := lt_of_le_of_ne (g x y e.1).2 ((X _).inj.ne e.2)
    obtain ⟨s,w⟩ := lasts p big d
    exact ⟨s,e.1,w⟩
  exact (a.union c).mono fun _ _ e => (em _).imp (fun d => ⟨e,d⟩) (fun d => ⟨e,d⟩)

end
end Voronoi.Reach
