import Voronoi.Suffix.Trial

/-!
# Counting one representative on each short key
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

namespace Board
variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem rows (h : ∀ o, (univ.image (f.name o)).card ≤ M) :
    Fintype.card f.Row ≤ 3*M := by
  rw [Fintype.card_coe]
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun o _ => h o)).trans_eq ?_
  rw [sum_const,card_univ,smul_eq_mul]
  rfl

omit [Nonempty ι] in
theorem size : Fintype.card f.Row ≤ 3 * Fintype.card ι :=
  f.rows (fun _ => card_image_le.trans_eq card_univ)

variable [Fintype α] [Fintype γ] [LinearOrder ι]

theorem priced (vert : Fintype.card (Vertex α γ) ≤ 2^h)
    (card : 3 * Fintype.card ι ≤ 2^h)
    (w : f.Test u o b Joint.copies C) (r : ℕ) :
    (f.family u o).Priced (Joint.price b r h C) :=
  (f.check w).priced vert (f.size.trans card)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans card) r

theorem first (z : f.trio.Valid univ)
    (key : ∀ i j, f.name none i = f.name none j → u i = u j → i = j)
    (m : ∀ o, (univ.image (f.name o)).card ≤ M)
    (vert : Fintype.card (Vertex α γ) ≤ 2^h)
    (card : 3 * Fintype.card ι ≤ 2^h)
    (test : ∀ o, f.Test u o b Joint.copies C) (r : ℕ) :
    Fintype.card ι ≤ Lookup.cost 3 (Joint.price b r h C) * (3*M) :=
  (f.triangle z key).count (fun _ => f.rows m)
    (fun o => f.priced vert card (test o) r)

end Board

end
end Voronoi.Suffix
