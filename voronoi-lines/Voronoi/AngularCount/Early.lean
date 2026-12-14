import Voronoi.Reach.Median

/-!
# A minimum at the median supplies a reference throughout a half-list
-/

namespace Voronoi.AngularCount

open Finset Exponent Exponent.Count Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β : Type} {m n h k q l : ℕ} {a b c d t x y z : α} {E : Finset (α × α)}
variable {r : α → ℕ} {w : α → α → ℝ} {p u : α → ℝ} {s v J : ℝ}
variable {F : α → α → Prop} {left : α → Prop}

variable {X : Fin m → α → ℝ} {G : α → α → Prop}

def AffineOrder (X : Fin m → α → ℝ) :=
  ∀ ⦃i j k⦄, i ≤ j → j ≤ k → ∀ ⦃x y⦄, X i x < X i y → X k x < X k y → X j x < X j y

theorem AffineOrder.restrict (h : AffineOrder X) (t : Fin n ↪o Fin m) :
    AffineOrder (X ∘ t) := fun _ _ _ l r _ _ a b =>
    h (t.monotone l) (t.monotone r) a b

open Reach in
theorem persists (h : AffineOrder X) (big : 2*n+1 ≤ m)
    (lt : X (middle big) x ≤ X (middle big) y) :
    ∃ d, ∀ i, X (half big d i) x ≤ X (half big d i) y := by
  by_cases a : ∀ i, X (half big false i) x ≤ X (half big false i) y
  · exact ⟨false,a⟩
  push Not at a
  obtain ⟨i,g⟩ := a
  refine ⟨true,?_⟩
  intro j
  by_contra! p
  have one : half big false i ≤ middle big := i.isLt.le
  have two : middle big ≤ half big true j := by
    change n ≤ n+1+j.val
    omega
  exact lt.not_gt (h one two g p)

variable [Fintype α] [DecidableEq α]

theorem one (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (u : ∀ ⦃x y z⦄, G x z → G y z → x = y) : Sparse univ G q 1 := by
  refine Reach.right_small lr ?_
  intro z
  rw [card_le_one]
  exact fun _ a _ b => u (mem_filter.mp a).2 (mem_filter.mp b).2

def Prior (X : Fin m → α → ℝ) (G : α → α → Prop) (x y : α) : Prop :=
  ∃ a, G a y ∧ a ≠ x ∧ ∀ i, X i a ≤ X i x

open Reach in
theorem select (h : AffineOrder X) (big : 2*n+1 ≤ m)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (test : ∀ (t : Fin n ↪o Fin m) (F : α → α → Prop),
      (∀ ⦃x y⦄, F x y → G x y) → (∀ ⦃x y⦄, F x y → Prior (X ∘ t) G x y) →
      Sparse univ F q l) : Sparse univ G q (1+2*l) := by
  let z := X (middle big)
  have pick (y) : ∃ a, ∀ x, G x y → G a y ∧ z a ≤ z x := by
    by_cases g : ∃ x, G x y
    · obtain ⟨x,e⟩ := g
      obtain ⟨a,u,v⟩ := exists_min_image (univ.filter (G · y)) z
        ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      exact ⟨a,fun x f => ⟨(mem_filter.mp u).2,v x (mem_filter.mpr ⟨mem_univ _,f⟩)⟩⟩
    · exact ⟨y,fun x e => (g ⟨x,e⟩).elim⟩
  choose A g using pick
  let B x y := G x y ∧ A y = x
  let C x y := G x y ∧ A y ≠ x
  have a : Sparse univ B q 1 := 
    one (fun _ _ z => lr z.1) fun _ _ _ a b => a.2.symm.trans b.2
  let H (d : Bool) x y := G x y ∧ Prior (X ∘ half big d) G x y
  have c : Sparse univ C q (2*l) := by
    refine Sparse.finite H (by simp) ?_ (fun d => test (half big d) _
      (fun _ _ e => e.1) (fun _ _ e => e.2))
    intro x y e
    obtain ⟨b,w⟩ := persists h big (g y x e.1).2
    exact ⟨b,e.1,A y,(g y x e.1).1,e.2,w⟩
  exact (a.union c).mono fun _ _ e => (em _).imp (fun d => ⟨e,d⟩) (fun d => ⟨e,d⟩)

end
end Voronoi.AngularCount
