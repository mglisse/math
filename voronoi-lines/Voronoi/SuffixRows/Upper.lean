import Voronoi.SuffixRows.Price
import Voronoi.Charges.Cost

/-!
# The joint interval bound with independently ordered stars
-/

namespace Voronoi.SuffixRows

open Finset Timeline Endpoint Tickets Joint Lookup Relation Suffix
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

def cost (b r h C D : ℕ) :=
  Lookup.cost 3 (JointRows.price b r h C) * 3 +
    Deadline.cost (JointRows.price b r h C) D * 4

theorem cost_rate {x y c d : ℕ → ℕ} (a : Tier.Rate .height 0 y)
    (s : Tier.Room x) (g : Tier.Rate .height 1 c) (l : Tier.Rate .height 1 d) :
    Tier.Rate .height 1 (fun h => cost (y h) (JointRows.depth (x h)) (x h) (c h) (d h)) :=
  ((Charges.lookup 3 (JointRows.price_rate a s g)).mul (.const 3)).add
    ((Charges.deadline (JointRows.price_rate a s g) l).mul (.const 4))

variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]
variable [Fintype γ] [Fintype α] [LinearOrder ι] [Fintype κ]
variable {color : ι → κ}

def Cases (f : Board ι α β γ) (u : ι → ℕ) (color : ι → κ) (b C D : ℕ) :=
  ((∀ i j, f.name none i = f.name none j → u i = u j → i = j) ∧
    ∀ o, Test f u o b Joint.copies C) ∨
  ((∀ i j, f.name none i = f.name none j → color i = color j) ∧
    f.ColorRule u color ∧ f.trio.Local univ color D ∧
    ∀ e, Test f u (some e) b Joint.copies C)

theorem upper (z : f.trio.Valid univ) (w : Cases f u color b C D)
    (m : ∀ o, (univ.image (f.name o)).card ≤ M)
    (vert : Fintype.card (Vertex α γ) ≤ 2^h)
    (card : 3 * Fintype.card ι ≤ 2^h) (r : ℕ) :
    Fintype.card ι ≤ cost b r h C D * M := by
  rw [cost,add_mul,mul_assoc,mul_assoc]
  rcases w with ⟨x,y⟩|⟨a,v,d,t⟩
  · exact (first f z x m vert card y r).trans (Nat.le_add_right ..)
  exact (second f z a v d m vert card t r).trans (Nat.le_add_left ..)

end
end Voronoi.SuffixRows
