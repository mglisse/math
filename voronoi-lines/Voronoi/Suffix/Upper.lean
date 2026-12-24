import Voronoi.Suffix.Demand

/-!
# Cost at any fixed number of logarithms
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

def cost (b r h C D : ℕ) :=
  Lookup.cost 3 (Joint.price b r h C) * 3 +
    Deadline.cost (Joint.price b r h C) D * 4

open Agreement

theorem cost_bound (b : ℕ) {c d : ℕ → ℕ} (a : Bound r c) (l : Bound r d) :
    Bound r (fun h => cost b r h (c h) (d h)) :=
  ((Lookup.cost_bound 3 (Joint.price_bound b a)).mul (Bound.const 3)).add
    ((Deadline.cost_bound (Joint.price_bound b a) l).mul (Bound.const 4))

namespace Board
variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]
variable [Fintype γ] [Fintype α] [LinearOrder ι] [Fintype κ]
variable {color : ι → κ}

def Cases (f : Board ι α β γ) (u : ι → ℕ) (color : ι → κ) (b C D : ℕ) :=
  ((∀ i j, f.name none i = f.name none j → u i = u j → i = j) ∧
    ∀ o, f.Test u o b Joint.copies C) ∨
  ((∀ i j, f.name none i = f.name none j → color i = color j) ∧
    f.ColorRule u color ∧ f.trio.Local univ color D ∧
    ∀ e, f.Test u (some e) b Joint.copies C)

theorem upper (z : f.trio.Valid univ) (w : f.Cases u color b C D)
    (m : ∀ o, (univ.image (f.name o)).card ≤ M)
    (vert : Fintype.card (Vertex α γ) ≤ 2^h)
    (card : 3 * Fintype.card ι ≤ 2^h) (r : ℕ) :
    Fintype.card ι ≤ cost b r h C D * M := by
  rw [cost,add_mul,mul_assoc,mul_assoc]
  rcases w with ⟨x,y⟩|⟨a,v,d,t⟩
  · exact (f.first z x m vert card y r).trans (Nat.le_add_right ..)
  exact (f.second z a v d m vert card t r).trans (Nat.le_add_left ..)

end Board

end
end Voronoi.Suffix
