import Voronoi.Depths.Index

/-!
# Changes in the nearest ancestor record during a traversal
-/

namespace Voronoi.Depths

open Finset Branches
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ]
variable {A R V U : Finset γ} {j : γ → ℤ} {F n k : ℕ} {a b c d v w : γ}
variable {G H L : ℤ} {f g : γ → γ}
variable {E : Finset γ} {u : γ} {δ : Type} [LinearOrder δ] {p : γ → δ}

/-- For each record we see its whole subtree in one stretch. -/
def state (p : γ → δ) (a v : γ) : ℕ :=
  if a ≤ v then 1 else if p v < p a then 0 else 2

def number (A : Finset γ) (p : γ → δ) (v : γ) := ∑ a ∈ A, state p a v

theorem numbered (A V : Finset γ) (p : γ → δ) :
    (V.image (number A p)).card ≤ 2*A.card + 1 := by
  have sub : V.image (number A p) ⊆ range (2*A.card + 1) := by
    intro x h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    refine mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (sum_le_sum (s:=A) (g:=fun _ => 2) (f:=fun a => state p a v)
      (by intro i _; change state p i v ≤ 2; unfold state; split_ifs <;> decide)).trans (by simp [mul_comm])
  exact (card_le_card sub).trans (le_of_eq (card_range _))

theorem ordered (o : Traversal p) (e : p v ≤ p w) (a : γ) :
    state p a v ≤ state p a w := by
  have h : a ≤ v → p a ≤ p w := fun f => (o.mono f).trans e
  have b : a ≤ w → p a ≤ p v → a ≤ v := fun f g => o.between f g e
  unfold state
  split_ifs <;> grind

theorem consecutive (o : Traversal p) (l : p v ≤ p u) (r : p u ≤ p w)
    (e : number A p v = number A p w) : number A p u = number A p v :=
  le_antisymm ((sum_le_sum (fun a _ => ordered o r a)).trans_eq e.symm)
    (sum_le_sum (fun a _ => ordered o l a))

theorem fixed (o : Traversal p) (e : number A p v = number A p w) (m : a ∈ A) :
    a ≤ v ↔ a ≤ w := by
  have f : ∀ {x y}, p x ≤ p y → number A p x = number A p y →
      state p a x = state p a y := by
    intro x y l h
    exact (ordered o l a).eq_or_lt.resolve_right fun q => h.not_lt
      (sum_lt_sum (fun b _ => ordered o l b) ⟨a,m,q⟩)
  have s : state p a v = state p a w :=
    (le_total (p v) (p w)).elim (fun l => f l e) (fun l => (f l e.symm).symm)
  unfold state at s
  split_ifs at s <;> grind

end
end Voronoi.Depths
