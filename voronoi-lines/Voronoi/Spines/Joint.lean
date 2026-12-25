import Voronoi.Spines.Meet

/-!
# A cut rule with cost linear in the input size
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

def rule : ℕ → ℕ → Rule
  | 0, M => Agreement.cuts 0 M
  | r+1, M => make r M (rule r (bits M))

def fee : ℕ → ℕ
  | 0 => 3
  | r+1 => invoice r (fee r)

theorem own (r M : ℕ) : Own (rule r M) M := by
  intro A i a h
  cases r with
  | zero => exact Agreement.own a h 0
  | succ r => exact mem_union_left _ a

theorem small (h : M ≤ Towers.tower r + 1) : Small (rule r M) (fee r) := by
  induction r generalizing M with
  | zero =>
    intro A
    simpa only [rule,fee,toll,pow_zero,one_mul,Nat.zero_add,pow_one] using charge h A
  | succ r ih =>
    have u := lower_tower h
    exact make_small (ih u) u

/-- Keeping a second, asymmetric statement avoids a square in the recursion. -/
theorem joint (r M : ℕ) :
    Meet (rule r M) (Agreement.cuts r M) M (mixed r) ∧
    Meet (rule r M) (rule r M) M (Panels.all r) := by
  induction r generalizing M with
  | zero => exact ⟨basic M 0,basic M 0⟩
  | succ r ih =>
    obtain ⟨a,b⟩ := ih (bits M)
    exact ⟨asymm (own r (bits M)) a,symm (own r (bits M)) a b⟩

theorem linear (h : M ≤ Towers.tower r + 1) :
    ∃ Q : Rule, (∀ A, (Q A).card ≤ fee r * A.card) ∧
      ∀ A B f, Rising (Panels.all r) f → (∀ i < Panels.all r, f i ≤ M) →
        Alternate (Panels.all r) A B f → Agreed (Panels.all r) f (Q A) (Q B) :=
  ⟨rule r M,small h,(joint r M).2⟩

end
end Voronoi.Spines
