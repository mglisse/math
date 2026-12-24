import Voronoi.Farthest.Front

/-!
# A farthest-first prefix works at all radii already covered
-/

namespace Voronoi.Farthest

open Finset
open scoped Classical
noncomputable section

variable {α β E : Type} [PseudoMetricSpace E] {V U : Finset α} {x y z : α} {a b : ℝ}
variable {f : α → β} {Z : α → E} {r : α → ℕ} {m n : ℕ}

def Alone (f : α → β) (Z : α → E) (U : Finset α) (r : α → ℕ) (y : α) (a : ℝ) :=
  ∀ z ∈ U, f z = f y → r z ≤ r y → dist (Z z) (Z y) ≤ a → z = y

def Private (f : α → β) (Z : α → E) (U : Finset α) (r : α → ℕ) (x : α) (a : ℝ) :=
  ∃ y ∈ U, f y = f x ∧ dist (Z x) (Z y) ≤ a ∧ Alone f Z U r y a

structure Prefix (f : α → β) (Z : α → E) (V U : Finset α) (r : α → ℕ) : Prop where
  sub : U ⊆ V
  size : ∀ x ∈ U, r x < U.card
  apart : ∀ a, 0 ≤ a → ¬Covers f Z V U a → ∀ y ∈ U, ∀ z ∈ U, f z = f y →
    dist (Z z) (Z y) ≤ a → z = y
  done : ∀ a, 0 ≤ a → Covers f Z V U a → ∀ x ∈ V, Private f Z U r x a

namespace Prefix

theorem empty (f : α → β) (Z : α → E) (V : Finset α) :
    Prefix f Z V ∅ (fun _ => 0) := by
  refine ⟨empty_subset _,by simp,by simp,?_⟩
  intro a _ h x m
  obtain ⟨y,e,_⟩ := h x m
  exact (notMem_empty y e).elim

variable (h : Prefix f Z V U r)
include h

theorem separated (x : α) (p : 0 ≤ a) (n : ¬Covers f Z V U a) (g : ¬Seen f Z U x a)
    (y) (u : y ∈ insert x U) (z) (w : z ∈ insert x U) (e : f z = f y)
    (d : dist (Z z) (Z y) ≤ a) : z = y := by
  rcases mem_insert.mp u with rfl|uy
  · rcases mem_insert.mp w with l|w
    · exact l
    exact (g ⟨z,w,e,(dist_comm _ _).le.trans d⟩).elim
  rcases mem_insert.mp w with rfl|w
  · exact (g ⟨y,uy,e.symm,d⟩).elim
  exact h.apart _ p n _ uy _ w e d

theorem add (proper : U ⊂ V) :
    ∃ W r', Prefix f Z V W r' ∧ W.card = U.card+1 := by
  obtain ⟨x,m,k,g⟩ := next f Z proper
  let r' := Function.update r x U.card
  have eq (z) (u : z ∈ U) : r' z = r z :=
    Function.update_of_ne (show z ≠ x by rintro rfl; exact k u) _ _
  have top : r' x = U.card := Function.update_self ..
  have size := card_insert_of_notMem k
  refine ⟨insert x U,r',⟨insert_subset_iff.mpr ⟨m,h.sub⟩,?_,?_,?_⟩,size⟩
  · intro y u
    rw [size]
    rcases mem_insert.mp u with l|u
    · rw [l,top]; exact Nat.lt_succ_self _
    rw [eq y u]
    exact (h.size _ u).trans (Nat.lt_succ_self _)
  · intro a p n
    have old : ¬Covers f Z V U a := by
      intro c
      apply n
      intro z e
      obtain ⟨y,u,w,l⟩ := c _ e
      exact ⟨y,mem_insert_of_mem u,w,l⟩
    exact h.separated x p old (fun e => old (g a p e))
  intro a p cover z mz
  by_cases old : Covers f Z V U a
  swap
  · obtain ⟨y,u,e,d⟩ := cover _ mz
    exact ⟨y,u,e,d,fun _ w l _ => h.separated x p old (fun t => old (g a p t)) y u _ w l⟩
  obtain ⟨y,u,e,d,t⟩ := h.done _ p old _ mz
  refine ⟨y,mem_insert_of_mem u,e,d,?_⟩
  intro b w l low v
  rw [eq _ u] at low
  rcases mem_insert.mp w with v'|w
  · rw [v',top] at low
    exact ((h.size _ u).not_ge low).elim
  rw [eq _ w] at low
  exact t _ w l low v

end Prefix

end
end Voronoi.Farthest
