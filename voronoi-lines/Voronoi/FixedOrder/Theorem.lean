import Voronoi.FixedOrder.Limit

/-!
# One exponential in the tower height for fixed incident orders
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

def layers (k r : ℕ) := need (11*r+1) k (depth r)

theorem count (s : M ≤ Towers.tower r) (p : Basis V E W D P k (11*r+1) M)
    (many : layers k r < W.card) : E.card ≤ charge r * vertices V E := by
  apply le_trans _ (Nat.mul_le_mul_right _ (bill r))
  by_contra! h
  obtain ⟨_,_,_,_,v,b⟩ := reduction p (fit r) many h
  exact b.not_ge (Wages.single s v)

/-- Over all the layers the incident orders agree after breaking color
ties. Each tested edge set has its own k exceptions. -/
theorem uniform {D : Fin b → α → ℕ} (s : M ≤ Towers.tower r)
    (many : (11*r+2)*(24*((r+1)*916+4)+4)*k < b)
    (q : Agrees V E univ D P)
    (test : Safe V E univ D (22*r+5) k (11*r+1) M) :
    E.card ≤ 2^((r+1)*916+5) *
      ((E.image (V false)).card + (E.image (V true)).card) := by
  rw [← show 2*(11*r+1)+3 = 22*r+5 by omega] at test
  apply count s (D:=D) (W:=univ) (P:=P) (k:=k) ⟨q,test⟩
  rwa [layers,formula,depth,card_univ,Fintype.card_fin]

end
end Voronoi.FixedOrder
