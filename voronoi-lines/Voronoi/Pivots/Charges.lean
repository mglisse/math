import Voronoi.Pivots.Faults

/-!
# Every edge pays for only logarithmically many comparisons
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

def star (V : Bool → α → β) (F : Finset α) (a : Bool) (x : α) :=
  F.filter fun y => V a x = V a y

def Width (V : Bool → α → β) (F : Finset α) (t : ℕ) :=
  ∀ a x, x ∈ F → (star V F a x).card ≤ 2^t

theorem Width.sub (w : Width V E t) (u : F ⊆ E) : Width V F t :=
  fun a x m => (card_le_card (filter_subset_filter _ u)).trans (w a x (u m))

def charge (V : Bool → α → β) (F : Finset α) (P : α → α → Prop)
    (W : Finset ι) (D : ι → α → ℕ) (L : Bool → α → α) (t : ℕ) (a : Bool) (x : α) :=
  debit (star V F a x) W (terminal D L a) P t x

def Paths (V : Bool → α → β) (E F : Finset α) (P : α → α → Prop)
    (n : ℕ) (L : Bool → α → α) :=
  ∀ ⦃x⦄, x ∈ F → ∀ a, Arm V E P x a n (L a x)

theorem charge_size (p : Basis V E W D P k h M) (b : n ≤ h)
    (w : Paths V E F P n L) (t : ℕ) (m : x ∈ F) (a : Bool) :
    (charge V F P W D L t a x).card ≤ t*k := by
  let S := star V F a x
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right k (size S (pos S P) t x))
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun y l => ?_
  obtain ⟨r,z⟩ := mem_filter.mp (sub _ _ _ _ l)
  exact few p b z (w m _) (w r _)

end
end Voronoi.Pivots
