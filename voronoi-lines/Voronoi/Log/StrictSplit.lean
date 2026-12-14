import Voronoi.Exponent.Codes

/-!
# Common strict thresholds on ranks of distinct statistic values
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Split

variable {V : Finset α} {F G : α → α → Prop} {l : ℕ} [DecidableEq α]

def Across (b : Bool) (x c y : ℝ) :=
  if b then y < c ∧ c < x else x < c ∧ c < y

omit [DecidableEq α] in
theorem finish {f : α → ℝ}
    (ends : ∀ ⦃x y⦄, F x y → x ∈ V ∧ y ∈ V)
    (lt : ∀ ⦃x y u v⦄, F x y → F u v → f x < f v) :
    ∃ c, ∀ ⦃x y⦄, F x y → f x < c ∧ c < f y := by
  by_cases used : ∃ x y, F x y
  case neg => exact ⟨0,fun _ _ g => (used ⟨_,_,g⟩).elim⟩
  obtain ⟨a,b,t⟩ := used
  obtain ⟨i,hi,maxi⟩ := exists_max_image (V.filter fun x => ∃ y, F x y) f
    ⟨a,mem_filter.mpr ⟨(ends t).1,b,t⟩⟩
  obtain ⟨j,hj,minj⟩ := exists_min_image (V.filter fun y => ∃ x, F x y) f
    ⟨b,mem_filter.mpr ⟨(ends t).2,a,t⟩⟩
  obtain ⟨_,p⟩ := (mem_filter.mp hi).2
  obtain ⟨_,r⟩ := (mem_filter.mp hj).2
  obtain ⟨c,left,right⟩ := exists_between (lt p r)
  refine ⟨c,fun x y g =>
    ⟨(maxi x (mem_filter.mpr ⟨(ends g).1,y,g⟩)).trans_lt left,
    right.trans_le (minj y (mem_filter.mpr ⟨(ends g).2,x,g⟩))⟩⟩

theorem forward (f : α → ℝ) (size : V.card ≤ 2^h)
    (ends : ∀ ⦃x y⦄, F x y → x ∈ V ∧ y ∈ V)
    (inc : ∀ ⦃x y⦄, F x y → f x < f y)
    (test : ∀ (T : α → α → Prop) (c : ℝ), (∀ ⦃x y⦄, T x y → F x y) →
      (∀ ⦃x y⦄, T x y → f x < c ∧ c < f y) → Sparse V T q l) :
    Sparse V F q (h*l) := by
  let R := V.image f
  let d (x : α) := Ordered.rank R (f x)
  let A (x : α) := (range h).image (Rank.parent (d x))
  let T (t : ℕ × ℕ) (x y : α) :=
    F x y ∧ t ∈ A x ∧ t ∈ A y ∧ Rank.left (d x) t.1 ∧ ¬Rank.left (d y) t.1
  have bound {x} (hx : x ∈ V) : d x < 2^h :=
    (Ordered.rank_lt (mem_image_of_mem f hx)).trans_le (card_image_le.trans size)
  refine Sparse.collect A T (fun x => card_image_le.trans (card_range _).le) ?_ ?_
  · intro x y g
    obtain ⟨a,b⟩ := ends g
    have low : d x < d y := (Ordered.rank_order (mem_image_of_mem f a)
      (mem_image_of_mem f b)).mpr (inc g)
    obtain ⟨t,mt,eq,side⟩ := Rank.first_split (bound a) (bound b) low.ne
    have left : Rank.left (d x) t := by
      by_contra n
      exact low.not_ge (Rank.sides eq.symm (not_not.mp (side.not.mp n)) n).le
    have ax : Rank.parent (d x) t ∈ A x := mem_image_of_mem _ (mem_range.mpr mt)
    have ay : Rank.parent (d x) t ∈ A y := eq.symm ▸ mem_image_of_mem _ (mem_range.mpr mt)
    exact ⟨_,ax,ay,g,ax,ay,left,side.mp left⟩
  · intro t
    have order ⦃x y u v⦄ (e : T t x y) (r : T t u v) : f x < f v := by
      obtain ⟨a,_,ca⟩ := mem_image.mp e.2.1
      obtain ⟨b,_,cb⟩ := mem_image.mp r.2.2.1
      have l : a = t.1 := congrArg Prod.fst ca
      have m : b = t.1 := congrArg Prod.fst cb
      subst a b
      exact (Ordered.rank_order (mem_image_of_mem _ (ends e.1).1)
        (mem_image_of_mem _ (ends r.1).2)).mp (Rank.sides (ca.trans cb.symm)
          e.2.2.2.1 r.2.2.2.2)
    obtain ⟨c,sep⟩ := finish (fun _ _ g => ends g.1) order
    exact test (T t) c (fun _ _ g => g.1) sep

theorem one (f : α → ℝ) (size : V.card ≤ 2^h)
    (ends : ∀ ⦃x y⦄, F x y → x ∈ V ∧ y ∈ V)
    (ne : ∀ ⦃x y⦄, F x y → f x ≠ f y)
    (test : ∀ (T : α → α → Prop) (b : Bool) (c : ℝ), (∀ ⦃x y⦄, T x y → F x y) →
      (∀ ⦃x y⦄, T x y → Across b (f x) c (f y)) → Sparse V T q l) :
    Sparse V F q ((2*h)*l) := by
  let L := fun x y => F x y ∧ f x < f y
  let R := fun x y => F x y ∧ f y < f x
  have a : Sparse V L q (h*l) :=
    forward f size (fun _ _ g => ends g.1) (fun _ _ g => g.2)
      (fun T c sub sep => test T false c (fun _ _ e => (sub e).1) sep)
  have b : Sparse V R q (h*l) := by
    refine forward (fun i => -f i) size (fun _ _ g => ends g.1)
      (fun _ _ g => neg_lt_neg g.2) ?_
    intro T c sub sep
    refine test T true (-c) (fun _ _ e => (sub e).1) ?_
    intro x y g
    exact ⟨lt_neg.mpr (sep g).2,neg_lt.mp (sep g).1⟩
  rw [two_mul,add_mul]
  exact (a.union b).mono fun _ _ g => (ne g).lt_or_gt.imp (fun p => ⟨g,p⟩) (fun p => ⟨g,p⟩)

theorem all (f : Fin b → α → ℝ) (size : V.card ≤ 2^h)
    (ends : ∀ ⦃x y⦄, F x y → x ∈ V ∧ y ∈ V)
    (ne : ∀ ⦃x y⦄, F x y → ∀ i, f i x ≠ f i y)
    (test : ∀ (T : α → α → Prop) (a : Fin b → Bool) (c : Fin b → ℝ),
      (∀ ⦃x y⦄, T x y → F x y) →
      (∀ ⦃x y⦄, T x y → ∀ i, Across (a i) (f i x) (c i) (f i y)) → Sparse V T q l) :
    Sparse V F q ((2*h)^b*l) := by
  induction b generalizing F with
  | zero =>
    rw [pow_zero,one_mul]
    exact test F (fun _ => false) (fun _ => 0) (fun _ _ g => g) (fun _ _ _ i => i.elim0)
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    refine one (f 0) size ends (fun _ _ g => ne g 0) ?_
    intro T p c sub first
    refine ih (F:=T) (fun i => f i.succ) (fun _ _ g => ends (sub g))
      (fun _ _ g i => ne (sub g) i.succ) ?_
    intro U a d inc other
    refine test U (Fin.cons p a) (Fin.cons c d) (fun _ _ g => sub (inc g)) ?_
    intro x y g i
    cases i using Fin.cases with
    | zero => exact first (inc g)
    | succ i => simpa only [Fin.cons_succ] using other g i

end Split

end Voronoi.Log
