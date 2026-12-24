import Voronoi.Recursive.Test

/-!
# Restrict a timeline to its finite support
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

variable {T S : Finset ι}

def select (T S : Finset ι) := T.attach.filter (fun t => t.val ∈ S)

theorem selected {u : T} : u ∈ select T S ↔ u.val ∈ S := by simp [select]

theorem selected_card (h : S ⊆ T) : (select T S).card = S.card := by
  rw [← card_image_of_injective _ (Subtype.val_injective : Function.Injective (@Subtype.val ι (· ∈ T)))]
  congr 1
  ext i
  exact ⟨fun a => by
    obtain ⟨z,m,rfl⟩ := mem_image.mp a
    exact selected.mp m,fun a => mem_image.mpr ⟨⟨i,h a⟩,selected.mpr a,rfl⟩⟩

def take (U : Finset (α × α)) (A : α × α → Finset ι) (T : Finset ι) (e : α × α) :=
  if e ∈ U then select T (A e) else ∅

theorem taken {i : T} : i ∈ take U A T e ↔ e ∈ U ∧ i.val ∈ A e := by
  by_cases a : e ∈ U <;> simp [take,a,selected]

theorem supported (e : α × α) (h : (take U A T e).Nonempty) : e ∈ U :=
  (taken.mp h.choose_spec).1

theorem due (v : Valid P T) (c : Charged U A P) :
    tree.Due (take U A T) (fun x => select T (P x)) := by
  intro e a i m j n h
  have sep : Separated (A e) (P (side a e)) := by
    have q := c e (taken.mp m).1
    cases a
    · exact q.1
    · exact q.2
  obtain ⟨l,w,g,r⟩ := sep i.val (taken.mp m).2 j.val (taken.mp n).2 h
  exact ⟨⟨l,v _ w⟩,selected.mpr w,g,r⟩

variable [Fintype α]

theorem passes (lim : Limit U A b C) (T : Finset ι) : Limit U (take U A T) b C := by
  rintro F h ⟨w,m,l⟩
  exact lim F h ⟨fun i e => (w i e).val,fun i e => (taken.mp (m i e)).2,l⟩

theorem total (s : Inside U A T) : mass univ (take U A T) = mass U A := by
  unfold mass
  rw [← sum_subset (subset_univ U) (by intro e _ n; simp [take,n])]
  refine sum_congr rfl fun e a => ?_
  rw [take,if_pos a,selected_card (s e a)]

/-- On a finite nonempty time type the graph may be specified simply
by giving an upper bound U on the set of active pairs. -/
def FiniteBound (b m X : ℕ) : Prop :=
  ∀ ⦃α ι : Type⦄ [Fintype α] [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {U : Finset (α × α)} {A : α × α → Finset ι} {P : α → Finset ι}
    {C : ℕ}, Fintype.card ι ≤ m → (∀ e, (A e).Nonempty → e ∈ U) →
      Limit U A b C → tree.Due A P →
      mass univ A ≤ X * U.card + X * C * weight P

theorem estimate (bound : FiniteBound b m k) : Estimate b m k k := by
  intro α ι _ _ U A P T C size s v lim c
  rw [← total s]
  rcases T.eq_empty_or_nonempty with z|z
  · rw [total s]
    have a (e) (h : e ∈ U) : A e = ∅ := subset_empty.mp (z ▸ s e h)
    unfold mass
    rw [sum_eq_zero (fun e h => card_eq_zero.mpr (a e h))]
    exact Nat.zero_le _
  letI : Nonempty T := z.to_subtype
  have w : weight (fun x => select T (P x)) = weight P :=
    sum_congr rfl fun x _ => selected_card (v x)
  rw [← w]
  exact bound (by simpa using size) supported (passes lim T) (due v c)

end
end Voronoi.Recursive
