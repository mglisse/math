import Voronoi.Terminals.Continue
import Voronoi.Terminals.Layers

/-!
# A linear bound on the number of layers spent in all the extensions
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

theorem step (p : Basis V E W D P k h M) (q : Refines V E U F)
    (u : Ready V E U F W D P n) (t : n ≤ h) (w : W.card ≤ b)
    (big : loss b (d+1) * vertices U F < F.card) :
    ∃ (G : Finset α) (Y : Bool → α → Finset α) (I : Finset ι),
      Refines V E Y G ∧ I ⊆ W ∧ W.card ≤ I.card + 2*k ∧
        Ready V E Y G I D P (n+1) ∧ d * vertices Y G < G.card := by
  obtain ⟨lo,hi,z⟩ := u n le_rfl
  obtain ⟨T,Z,I,r,s,j,a,c⟩ := layers p q z t w big
  obtain ⟨G,y,o,v⟩ := advance (p.layers s).agree q (u.keep (.id ..) s)
    (show Window V E U F I D P n lo hi from
      ⟨z.left,z.right,fun _ l => z.valid (s l),fun _ _ _ arm _ l => z.covers arm (s l)⟩) r a c
  exact ⟨G,Z,I,q.trans y,s,j,o,v⟩

def cost (b d : ℕ) : ℕ → ℕ
  | 0 => d
  | n+1 => loss b (cost b d n + 1)

theorem cost_move (b d n : ℕ) :
    cost b (loss b (d+1)) n = cost b d (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change loss b (cost b (loss b (d+1)) n + 1) = loss b (cost b d (n+1) + 1)
    rw [ih]

end
end Voronoi.Terminals
