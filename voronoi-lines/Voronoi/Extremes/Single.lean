import Voronoi.Extremes.Pass
import Voronoi.Wages.Statement

/-!
# Reduction to a single layer, for arbitrary color range
-/

namespace Voronoi.Extremes

open Finset Fast Homogeneous Cohesion Terminals
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

def required (k h : ℕ) := 16 * (h+1) * k
def tested (h : ℕ) := 2*h+3
def fee (b h d : ℕ) := loss b (Terminals.cost b (b*d) (h+1))

theorem reduction (s : Safe V E W D (tested h) k h M)
    (w : W.card ≤ b) (t : required k h < W.card)
    (z : fee b h d * vertices V E < E.card) :
    ∃ (δ : Type) (G : Finset α) (Z : Bool → α → δ) (i : ι),
      Refines V E Z G ∧ i ∈ W ∧ Proper Z G (D i) h M ∧ d * vertices Z G < G.card := by
  have l : 4*((h+1)*(2*k)+(h+1)*(2*k)) < W.card := by
    rwa [show 4*((h+1)*(2*k)+(h+1)*(2*k)) = required k h by unfold required; ring]
  obtain ⟨F,A,J,P,q,u,r,c,x,y⟩ := initial s w l z
  obtain ⟨δ,G,Z,i,f,j,o,v⟩ := obtain_layer ⟨c,x⟩ r ((card_le_card u).trans w) y
  exact ⟨δ,G,Z,i,q.trans f,u j,o,v⟩

theorem single (p : Proper V E c (Pace.length r) M) :
    E.card ≤ Pace.cost 1 r M * vertices V E := by
  have many : Pace.layers 0 r < (univ : Finset (Fin 1)).card := by
    rw [Wages.layer_formula,card_univ,Fintype.card_fin,mul_zero,mul_zero]; decide
  have s : Safe V E univ (fun _ : Fin 1 => c) (Pace.size r) 0 (Pace.length r) M := by
    intro S sub _ W _ n
    obtain ⟨i,m⟩ := card_pos.mp n
    exact ⟨i,m,p.sub sub⟩
  have y := Pace.count s many
  rw [Fintype.card_fin] at y
  exact y

end
end Voronoi.Extremes
