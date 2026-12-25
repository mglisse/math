import Voronoi.SuffixRows.Check
import Voronoi.Suffix.Demand
import Voronoi.JointRows.Cost

/-!
# The two methods to pay for a repeated short row
-/

namespace Voronoi.SuffixRows

open Finset Timeline Endpoint Tickets Joint Lookup Relation Suffix
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]

variable [Fintype α] [Fintype γ] [LinearOrder ι]

theorem priced (vert : Fintype.card (Vertex α γ) ≤ 2^h)
    (card : 3 * Fintype.card ι ≤ 2^h)
    (w : Test f u o b Joint.copies C) (r : ℕ) :
    (f.family u o).Priced (JointRows.price b r h C) :=
  (check f w).priced vert (f.size.trans card)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans card) r

theorem first (z : f.trio.Valid univ)
    (key : ∀ i j, f.name none i = f.name none j → u i = u j → i = j)
    (m : ∀ o, (univ.image (f.name o)).card ≤ M)
    (vert : Fintype.card (Vertex α γ) ≤ 2^h)
    (card : 3 * Fintype.card ι ≤ 2^h)
    (test : ∀ o, Test f u o b Joint.copies C) (r : ℕ) :
    Fintype.card ι ≤ Lookup.cost 3 (JointRows.price b r h C) * (3*M) :=
  (f.triangle z key).count (fun _ => f.rows m)
    (fun o => priced f vert card (test o) r)

variable [Fintype κ] {color : ι → κ}

theorem second (z : f.trio.Valid univ)
    (key : ∀ i j, f.name none i = f.name none j → color i = color j)
    (w : f.ColorRule u color) (loc : f.trio.Local univ color D)
    (m : ∀ o, (univ.image (f.name o)).card ≤ M)
    (vert : Fintype.card (Vertex α γ) ≤ 2^h)
    (card : 3 * Fintype.card ι ≤ 2^h)
    (test : ∀ e, Test f u (some e) b Joint.copies C) (r : ℕ) :
    Fintype.card ι ≤ Deadline.cost (JointRows.price b r h C) D * (4*M) := by
  obtain ⟨last,g⟩ := f.latest u
  have ck : units univ f.trio.short color ≤ (univ.image (f.name none)).card :=
    Knows.card fun i _ j _ e => Prod.ext (f.know e) (key i j e)
  have size : Fintype.card f.Row + (univ.image last).card ≤ 4*M := by
    have d := f.rows m
    have t : (univ.image last).card ≤ M :=
      (show (univ.image last).card ≤ (univ.image (f.name none)).card from
        Knows.card fun _ _ _ _ e => g.same _ _ e).trans (m none)
    omega
  have l := f.by_color (u:=u) loc
    (ck.trans ((m none).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))))
  have p := fun e => priced f vert card (test e) r
  rcases w with ⟨t,a⟩|⟨t,a⟩
  · exact (g.deadline t a).count (f.recover z) l p size
  exact (g.escape t a).count (f.recover z) l p size

end
end Voronoi.SuffixRows
