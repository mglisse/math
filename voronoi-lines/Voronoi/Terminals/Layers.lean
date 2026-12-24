import Voronoi.Terminals.Separate

/-!
# Getting simultaneous separation without a fixed fractional loss
-/

namespace Voronoi.Terminals

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

theorem intersection (s : ∀ a, L a ⊆ W) (p : ∀ a, (W \ L a).card ≤ k) :
    W.card ≤ (L false ∩ L true).card + 2*k := by
  have x := card_sdiff_add_card_eq_card (s false)
  have y := card_sdiff_add_card_eq_card (s true)
  have z := card_inter_add_card_union (L false) (L true)
  have u := card_le_card (union_subset (s false) (s true))
  have a := p false
  have b := p true
  omega

theorem layers (p : Basis V E W D P k h M) (q : Refines V E U F)
    (u : Window V E U F W D P n lo hi) (t : n ≤ h) (w : W.card ≤ b)
    (big : loss b d * vertices U F < F.card) :
    ∃ (G : Finset α) (Y : Bool → α → Finset α) (I : Finset ι),
      Refines U F Y G ∧ I ⊆ W ∧ W.card ≤ I.card + 2*k ∧
        DisjointEnds Y G I D P lo hi ∧ d * vertices Y G < G.card := by
  have a := p.agree.strict.sub q.sub
  obtain ⟨G,Y,L,r,o⟩ := common U (fun x _ j => separated a (u.valid j) x) w big
  have l := mask_loss p q u t r (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) o))
  exact ⟨G,Y,L false ∩ L true,copies r,inter_subset_left.trans (r.use false),
    intersection r.use l,disjoint_ends a r,o⟩

end
end Voronoi.Terminals
