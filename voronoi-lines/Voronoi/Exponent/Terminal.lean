import Voronoi.Exponent.Program

/-!
# Terminating at individual marks

At a single mark the active pair graph uses at most four labels.
In particular it cannot contain three disjoint edges, one of the
requirements for the excluded model. The same final stage can
also be applied to an empty branch.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α ι : Type*} [DecidableEq α] {S V : Finset α}
variable {A : α × α → Finset ι} {B R q : ℕ}

namespace Program

open Layers

def onMark (S : Finset α) (x y : α) := x ∈ S ∧ y ∈ S ∧ x ≠ y

omit [DecidableEq α] in
theorem onMark_simple (S : Finset α) : Simple (onMark S) :=
  ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun _ h => h.2.2 rfl⟩

theorem terminal_excluded (small : S.card ≤ 4) : ¬ Model (onMark S) V q := by
  rintro ⟨W,_,_,M,m,three,_⟩
  have pair : (M : Set (α × α)).PairwiseDisjoint ends :=
    fun e he f hf => m.disj e he f hf
  have sub : used M ⊆ S := by
    intro x hx
    obtain ⟨e,he,b⟩ := mem_biUnion.mp hx
    obtain ⟨a,c,_⟩ := (m.mem e he).2.2
    exact (insert_subset a (singleton_subset_iff.mpr c)) b
  have count : (used M).card = 3*2 := by
    rw [used,card_biUnion pair]
    calc
      _ = ∑ _e ∈ M, 2 := by
        apply sum_congr rfl
        intro e he
        simp [ends,(m.mem e he).2.2.2.2]
      _ = _ := by simp [three]
  exact (by omega : ¬ 3*2 ≤ S.card) (count.ge.trans (card_le_card sub))

def point (ι : Type*) : Traces ι Unit where
  node _ _ := ()
  earlier _ _ := rfl
  root := ()
  start _ := rfl

def done (A : Finset ι) (B R : ℕ) : Stage (point ι) A 1 B R 0 where
  stop _ := 0
  paid _ _ := False
  depth _ _ := by decide
  cost _ _ := by simp [Step.remaining]
  next := by
    intro t _
    exact ⟨∅,∅,by simp,by simp,fun _ _ h => (Nat.not_lt_zero t h).elim⟩

def terminal (q B R : ℕ) (V S : Finset α) (small : S.card ≤ 4)
    (edges : ∀ e, ∀ _i ∈ A e, onMark S e.1 e.2) : Program V A (point ι) Unit q 1 1 B R 0 where
  route e := done (A e) B R
  G _ _ := onMark S
  available _ _ := {()}
  classes := ⟨fun _ _ => onMark_simple S,fun _ _ => terminal_excluded small,
    fun _ _ => by simp,fun _ _ _ _ _ => by simp⟩
  listed e i hi _ := ⟨(),edges e i hi⟩

theorem terminal_finished (q B R : ℕ) (V S : Finset α) (small : S.card ≤ 4)
    (edges : ∀ e, ∀ _i ∈ A e, onMark S e.1 e.2) :
    (terminal q B R V S small edges).Finished :=
  fun _ _ _ => Nat.zero_lt_one

end Program
end Voronoi.Exponent.Count
