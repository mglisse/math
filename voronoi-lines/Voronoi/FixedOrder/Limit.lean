import Voronoi.FixedOrder.Groups

/-!
# Counting with a fixed incident order on all layers
-/

namespace Voronoi.FixedOrder

open Finset Fast Homogeneous Cohesion Pivots Screen
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

variable {X : Finset α → Prop} {N : ℕ}

theorem reduction (p : Basis V E W D P k h M)
    (b : 4*initial h d ≤ 2^t) (many : need h k t < W.card)
    (big : 2*(4*initial h d) * vertices V E < E.card) :
    ∃ (F : Finset α) (U : Bool → α → Finset α) (i : ι),
      i ∈ W ∧ Proper U F (D i) h M ∧ d * vertices U F < F.card := by
  obtain ⟨_,U,y,g,w⟩ := split p (by unfold initial; omega) b big
  obtain ⟨i,u,G,_,r,v⟩ := layer y g many w
  exact ⟨G,U,i,u,v,r⟩

def depth (r : ℕ) := (r+1)*916 + 4
def charge (r : ℕ) := 2^((r+1)*916+5)

theorem fit (r : ℕ) :
    4*initial (11*r+1) (2^((r+1)*916)) ≤ 2^(depth r) := by
  rw [depth,pow_add,initial]
  have z : (r+1)*916 < 2^((r+1)*916) := Nat.lt_two_pow_self
  omega

theorem bill (r : ℕ) :
    2*(4*initial (11*r+1) (2^((r+1)*916))) ≤ charge r := by
  apply (Nat.mul_le_mul_left 2 (fit r)).trans_eq
  rw [charge,show (r+1)*916+5 = depth r+1 by rfl,pow_succ,mul_comm]

end
end Voronoi.FixedOrder
