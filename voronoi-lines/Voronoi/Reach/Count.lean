import Voronoi.Reach.Far

/-!
# Counting the selected long edges, including exceptions
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {X : Fin b → Scene α h} {o : Scene α h}

def Later (X : Fin b → Scene α h) (F : α → α → Prop) (n : ℕ) (u v : α) : Prop :=
  ∃ U : Finset (Fin b), n < U.card ∧ Follows X F U u v

def Excluded (X : Fin b → Scene α h) (F : α → α → Prop) (n : ℕ) (u v : α) : Prop :=
  F u v ∧ ¬ Later X F n u v

theorem single [Fintype α] (X : Fin b → Scene α h) (F : α → α → Prop)
    (many : 2*n < b) (v : α) :
    (univ.filter fun u => Excluded X F n u v).card ≤ 1 := by
  rw [card_le_one]
  intro x mx y my
  obtain ⟨f,s⟩ := (mem_filter.mp mx).2
  obtain ⟨g,t⟩ := (mem_filter.mp my).2
  by_contra ne
  let P (i) := (X i).r x < (X i).r y
  by_cases a : n < (univ.filter P).card
  · exact s ⟨_,a,f,y,g,fun i hi => (mem_filter.mp hi).2⟩
  have b : n < (univ.filter fun i => ¬ P i).card := by
    have := card_filter_add_card_filter_not (s:=univ) P
    rw [card_univ,Fintype.card_fin] at this
    omega
  exact t ⟨_,b,g,x,f,fun i hi =>
    lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hi).2) ((X i).inj.ne (Ne.symm ne))⟩

def each (b : ℕ) := 1 + 2^b*2

theorem one_word [Fintype α] [DecidableEq α] {g : Fin b → Digit h}
    (p : Checks X G k) (many : 2*loss k < b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (incl : ∀ ⦃x y⦄, F x y → Long X G L R g x y) :
    Sparse univ F q (each b) := by
  let H := Excluded X F (loss k)
  have a : Sparse univ H q 1 :=
    right_small (fun _ _ g => lr g.1) (single X F many)
  have d : Sparse univ (Later X F (loss k)) q (2^b*2) := by
    refine Sparse.finite (fun (U : Finset (Fin b)) x y => loss k < U.card ∧ Follows X F U x y)
      (by simp) (fun _ _ g => g) ?_
    intro U
    by_cases big : loss k < U.card
    · exact (left_small (fun _ _ e => lr e.1) (two p incl U big)).mono fun _ _ g => g.2
    · exact Sparse.empty fun _ _ g => big g.1
  refine (a.union d).mono ?_
  intro x y g
  exact or_iff_not_imp_right.mpr fun h => ⟨g,h⟩

def total (b h : ℕ) := ((Nat.log 2 h+1)*(2*2))^b * each b

theorem slow (b : ℕ) : Slow (total b) :=
  (((Slow.log.add (Slow.const 1)).mul (Slow.const (2*2))).pow b).mul (Slow.const _)

theorem longs [Fintype α] [DecidableEq α]
    (p : Checks X G k) (many : 2*loss k < b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (incl : ∀ ⦃x y⦄, F x y → Refs X G L R x y)
    (cl : ∀ ⦃x y⦄, F x y → ∀ i, ∃ d, Far (X i) L R x y d) :
    Sparse univ F q (total b h) := by
  let W (g : Fin b → Digit h) (x y) := F x y ∧ Long X G L R g x y
  refine Sparse.finite W (by simp [Digit,Band]) ?_ ?_
  · intro x y a
    choose f u using cl a
    exact ⟨f,a,incl a,u⟩
  · intro g
    exact one_word p many (fun _ _ z => lr z.1) (fun _ _ z => z.2)

end
end Voronoi.Reach
