import Voronoi.FixedOrder.Pass

/-!
# Reducing to a single layer for bounded degree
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

def need (h k t : ℕ) := 2*allowance h k t
def initial (h d : ℕ) := 2*d+(h+1)

theorem layer (p : Basis V E W D P k h M) (l : Width V E t)
    (many : need h k t < W.card) (big : initial h d * vertices V E < E.card) :
    ∃ i ∈ W, ∃ G ⊆ E, d*vertices V G < G.card ∧ Proper V G (D i) h M := by
  obtain ⟨F,u,g,H,c,y⟩ := Screen.iterated p l le_rfl big
  obtain ⟨i,w,G,q,b,a⟩ := select p y c many g
  exact ⟨i,w,G,q.trans u,b,a⟩

theorem bounded (p : Basis V E W D P k (Pace.length r) M) (l : Width V E t)
    (many : need (Pace.length r) k t < W.card) :
    E.card ≤ initial (Pace.length r) (Pace.cost 1 r M) * vertices V E := by
  by_contra! h
  obtain ⟨_,_,_,_,v,b⟩ := layer p l many h
  exact v.not_ge (Extremes.single b)

theorem formula (h k t : ℕ) : need h k t = (h+1)*(24*t+4)*k := by
  unfold need allowance per
  ring

end
end Voronoi.FixedOrder
