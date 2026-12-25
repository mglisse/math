import Voronoi.Pivots.Charges

/-!
# An order along each star away from the endpoints’ exceptions
-/

namespace Voronoi.Pivots

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

variable {t l u : ℕ} {R : α → ℕ} {v : α → β} {H : α → Finset ι}
open Repetition (row mid)

variable {L : Bool → α → α}

theorem star_eq (f : V a x = V a y) (F : Finset α) :
    star V F a x = star V F a y := by unfold star; rw [f]

theorem ordered_at (p : Agrees V E W D P) (w : Width V F t) (u : F ⊆ E)
    (m : x ∈ F) (l : y ∈ F) (f : V a x = V a y) (q : x = y ∨ P x y)
    (g : j ∈ W) (c : j ∉ charge V F P W D L t a x)
    (d : j ∉ charge V F P W D L t a y) :
    D j (L (!a) x) ≤ D j (L (!a) y) := by
  rcases q with rfl|h
  · exact le_rfl
  unfold charge at c d
  rw [← star_eq f] at d
  exact transfer (c:=terminal D L a j) (x:=x) (y:=y) (p.strict.sub ((filter_subset _ _).trans u)) p.total (w a x m)
    (mem_filter.mpr ⟨m,rfl⟩) (mem_filter.mpr ⟨l,f⟩) h (paid g c) (paid g d)

def exempt (V : Bool → α → β) (F : Finset α) (P : α → α → Prop)
    (W : Finset ι) (D : ι → α → ℕ) (L : Bool → α → α) (t : ℕ) (x : α) :=
  charge V F P W D L t false x ∪ charge V F P W D L t true x

theorem included (a : Bool) :
    charge V F P W D L t a x ⊆ exempt V F P W D L t x := by
  cases a
  · exact subset_union_left
  exact subset_union_right

theorem exempt_size (p : Basis V E W D P k h M) (b : n ≤ h)
    (w : Paths V E F P n L) (t : ℕ) (m : x ∈ F) :
    (exempt V F P W D L t x).card ≤ 2*(t*k) :=
  (card_union_le ..).trans ((Nat.add_le_add (charge_size p b w t m false)
    (charge_size p b w t m true)).trans_eq (two_mul _).symm)

end
end Voronoi.Pivots
