import Voronoi.OrderedLayers.Freeze

/-!
# From few comparison words to a uniform graph bound
-/

namespace Voronoi.OrderedLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {p t : ℕ} {L : Finset (Finset ι)} {v : α → β}

def rounds (k r : ℕ) := 4 * FixedOrder.layers k r + 1
def cost (b r p : ℕ) := 2^(1+(2*b+(r+1)*916+7)*p)

theorem count (s : M ≤ Towers.tower r) (q : Few V E W D c p)
    (many : rounds k r ≤ W.card) (test : Safe V E W D (22*r+5) k (11*r+1) M) :
    E.card ≤ cost (rounds k r) r p * vertices V E := by
  obtain ⟨I,w,z⟩ := exists_subset_card_eq many
  by_contra! h
  rw [cost,← price] at h
  obtain ⟨F,A,J,P,v,l,b,f,g⟩ := freeze (q.keep (.id ..) w) z.le
    (t:=FixedOrder.layers k r) (by rw [z,rounds]; omega) h (by unfold FixedOrder.charge; positivity)
  rw [← show 2*(11*r+1)+3 = 22*r+5 by omega] at test
  exact g.not_ge (FixedOrder.count s (D:=D) (P:=P) ⟨f,v.keep (l.trans w) test⟩ b)

theorem uniform {D : Fin b → α → ℕ} (s : M ≤ Towers.tower r)
    (few : Few V E univ D c p)
    (many : 4*((11*r+2)*(24*((r+1)*916+4)+4)*k) < b)
    (test : Safe V E univ D (22*r+5) k (11*r+1) M) :
    E.card ≤ 2^(1+(2*b+(r+1)*916+7)*p) *
      ((E.image (V false)).card + (E.image (V true)).card) := by
  have t : rounds k r ≤ b := by
    rw [rounds,FixedOrder.layers,FixedOrder.formula,FixedOrder.depth]
    exact many
  apply (count s few (by simpa using t) test).trans
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_left (Nat.mul_le_mul_right p (by omega)) 1)

end
end Voronoi.OrderedLayers
