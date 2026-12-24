import Voronoi.Terminals.Step

/-!
# Keeping every length through the required arm length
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

theorem iterated (p : Basis V E W D P k h M) (w : W.card ≤ b)
    (t : n ≤ h+1) (big : cost b d n * vertices V E < E.card) :
    ∃ (δ : Type) (G : Finset α) (Z : Bool → α → δ) (I : Finset ι),
      Refines V E Z G ∧ I ⊆ W ∧ W.card ≤ I.card + n*(2*k) ∧
        Ready V E Z G I D P n ∧ d * vertices Z G < G.card := by
  induction n generalizing d with
  | zero =>
    exact ⟨β,E,V,W,.id ..,Subset.rfl,by simp,start V E W D P,big⟩
  | succ n ih =>
    rw [←cost_move] at big
    obtain ⟨γ,F,U,J,q,b,y,g,z⟩ := ih (by omega) big
    obtain ⟨G,Y,I,r,l,e,f,u⟩ := step (p.layers b) q g
      (by omega) ((card_le_card b).trans w) z
    exact ⟨_,G,Y,I,r,l.trans b,by rw [Nat.succ_mul]; omega,f,u⟩

/-- At every remaining edge there are two fixed continuation paths
per side per length. Each step spent at most 2k layers. -/
theorem descent (p : Basis V E W D P k h M) (w : W.card ≤ b)
    (big : cost b d (h+1) * vertices V E < E.card) :
    ∃ (δ : Type) (G : Finset α) (Z : Bool → α → δ) (I : Finset ι),
      Refines V E Z G ∧ I ⊆ W ∧ W.card ≤ I.card + (h+1)*(2*k) ∧
        Ready V E Z G I D P (h+1) ∧ d * vertices Z G < G.card :=
  iterated p w le_rfl big

end
end Voronoi.Terminals
