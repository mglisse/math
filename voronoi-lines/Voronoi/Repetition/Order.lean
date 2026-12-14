import Voronoi.Repetition.History

/-!
# Using the interval hypothesis on discarded siblings
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

section Rows

omit [Fintype α]

/-- For pairwise separated rows, any one column determines the
chronological order of the rows. -/
theorem order_rows (x : Fin b → F → ι) (m : ∀ i (e : F), x i e ∈ A e)
    (r : ∀ i j, i ≠ j → (∀ e f, x i e < x j f) ∨ ∀ e f, x j e < x i f) :
    Many F A b := by
  rcases F.eq_empty_or_nonempty with z | ne
  · exact ⟨x,m,fun _ _ _ e => by have u := e.2; simp [z] at u⟩
  let e : F := ⟨ne.choose,ne.choose_spec⟩
  let f := fun i => x i e
  have inj : Function.Injective f := by
    intro i j h
    by_contra v
    rcases r i j v with g | g
    · exact (g e e).ne h
    · exact (g e e).ne h.symm
  let W := univ.image f
  have c : W.card = b := by simp [W,card_image_of_injective _ inj]
  have sub : ∀ i, ∃ j, f j = W.orderEmbOfFin c i := fun i =>
    (mem_image.mp (W.orderEmbOfFin_mem c i)).imp fun _ h => h.2
  choose p hp using sub
  refine ⟨fun i => x (p i),fun i => m (p i),?_⟩
  intro i j lt
  have u : f (p i) < f (p j) := by
    rw [hp,hp]
    exact (W.orderEmbOfFin c).strictMono lt
  rcases r (p i) (p j) (fun h => u.ne (congrArg f h)) with a | a
  · exact a
  · exact (u.not_ge (a e e).le).elim

theorem side_rows {u : Fin b → ℕ} {a : Fin b → Bool}
    (p : ∀ e ∈ F, Side T (A e) v u a) : Many F A b := by
  have g : ∀ j (e : F), ∃ t ∈ history T (A e) 1 v,
      t ≤ u j ∧ (∀ i, i < j → u i < t) ∧ ∃ x ∈ A e, Outside T v t x (a j) :=
    fun j e => p _ e.2 j
  choose t mt hi lo x mx out using g
  apply order_rows x mx
  have d : ∀ i j, i < j → ∀ e f, x j f ∈ cell T (up v (t i e+1)) := by
    intro i j ij e f
    have q := (hi i e).trans_lt (lo j f i ij)
    exact cell_sub T (up_mono q (history_depth (mt j f)).le) (out j f).1
  have s : ∀ i j, i < j →
      (∀ e f, x i e < x j f) ∨ ∀ e f, x j e < x i f := by
    intro i j l
    cases z : a i
    · exact .inl fun e f => ((out i e).2 _ (d i j l e f)).1 z
    · exact .inr fun e f => ((out i f).2 _ (d i j l f e)).2 z
  exact fun i j ne => ne.lt_or_gt.elim (s i j) fun l => (s j i l).symm

end Rows

/-- A common word of cuts pays at most 2^b times the usual density,
using the two possible sides of each sibling. -/
theorem common_limit {u : Fin b → ℕ} (lim : Limit E A b D)
    (s : F ⊆ E) (p : ∀ e ∈ F, Accept (history T (A e) 1 v) u) :
    Cheap F (2^b*D) := by
  intro rate
  let G := fun a => F.filter (fun e => Side T (A e) v u a)
  have pay : ∀ a, ∑ e ∈ G a, min (rate e.1) (rate e.2) ≤ D * ∑ x, rate x := by
    intro a
    exact lim (G a) ((filter_subset _ _).trans s)
      (side_rows (a:=a) (u:=u) (T:=T) (v:=v) (fun _ m => (mem_filter.mp m).2)) rate
  calc
    _ ≤ ∑ e ∈ F, ∑ a : Fin b → Bool,
        if Side T (A e) v u a then min (rate e.1) (rate e.2) else 0 := by
      refine sum_le_sum fun e m => ?_
      obtain ⟨a,r⟩ := sides (p e m)
      exact le_trans (le_of_eq (if_pos r).symm) (single_le_sum
        (f:=fun a => if Side T (A e) v u a then min (rate e.1) (rate e.2) else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ a))
    _ = ∑ a, ∑ e ∈ G a, min (rate e.1) (rate e.2) := by
      rw [sum_comm]
      simp only [G,sum_filter]
    _ ≤ ∑ _a : Fin b → Bool, D * ∑ x, rate x := sum_le_sum (fun a _ => pay a)
    _ = _ := by simp [mul_assoc]

end
end Voronoi.Repetition
