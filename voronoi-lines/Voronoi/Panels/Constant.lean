import Voronoi.Panels.Group

/-!
# A block where both ranks stay in their respective bands
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

namespace Rows

variable (R : Rows v w a b n)

theorem constant (f : ℕ → ℕ) (h : Monotone f) (p : 0 < n) (z : ∀ i, f i < n) :
    ∃ i < n, f (R.l i) = f (R.u i) := by
  by_contra! e
  have rise (i : ℕ) (y : i < n) : f (R.l i) < f (R.u i) :=
    lt_of_le_of_ne (h (R.inside y)) (e i y)
  have bound (i : ℕ) (y : i < n) : i < f (R.u i) := by
    induction i with
    | zero => exact (Nat.zero_le _).trans_lt (rise 0 y)
    | succ i ih =>
      exact lt_of_le_of_lt (Nat.succ_le_of_lt ((ih (by omega)).trans_le
        (h (R.next i y).le))) (rise _ y)
  have := bound (n-1) (by omega)
  have := z (R.u (n-1))
  omega

end Rows

def groups (r : ℕ) := 2*r+3

theorem steady (R : Rows v w a b (groups r))
    (p : Panel v F G r c) (q : Panel w F G r c) :
    ∃ i < groups r, p.band (R.l i) = p.band (R.u i) ∧ q.band (R.l i) = q.band (R.u i) := by
  obtain ⟨i,l,e⟩ := R.constant (fun t => p.band t + q.band t)
    (fun _ _ h => Nat.add_le_add (p.up h) (q.up h)) (by unfold groups; omega)
    (fun i => by have := p.room i; have := q.room i; dsimp [groups]; omega)
  have := p.up (R.inside l)
  have := q.up (R.inside l)
  exact ⟨i,l,by omega,by omega⟩

theorem steady_left (R : Rows v w a b (groups r)) (p : Panel v F G r c) :
    ∃ i < groups r, p.band (R.l i) = p.band (R.u i) :=
  R.constant p.band p.up (by unfold groups; omega) (fun i => by
    have := p.room i
    unfold groups
    omega)

end
end Voronoi.Panels
