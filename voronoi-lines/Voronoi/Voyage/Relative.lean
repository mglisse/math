import Voronoi.Voyage.Priority

/-!
# Jumps between two uses of a key at comparable radii
-/

namespace Voronoi.Voyage

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

def Pairwise (a : Tape.Plan s I β₁) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → a.name none i = a.name none j → ∀ e,
    Link s.net f.pos (point f e) i j (s.coarse j).radius ∨
    Guard.band S i = Guard.band S j ∧
      Link s.net f.pos (point f e) i j (max (s.coarse i).radius (s.coarse j).radius)

theorem Near.pairwise (a : Near a₁) (sub : I ⊆ S.M) : Pairwise a₁ :=
  fun _ m _ l z e => .inl (a.link sub m l z e)

def Large (s : Scene f) (α : ℝ) (i : Finset S.label) :=
  10^22*(s.coarse i).radius ≤ S.r i*α

theorem precise_paid (m : i ∈ S.M) (l : j ∈ S.M) (u : Large s α i) (v : Large s α j)
    (h : Link s.net f.pos (point f e) i j (s.coarse j).radius ∨
      Guard.band S i = Guard.band S j ∧
      Link s.net f.pos (point f e) i j (max (s.coarse i).radius (s.coarse j).radius)) :
    Paid s e i j (S.r j * (2*α)) := by
  unfold Large at u v
  rcases h with y|⟨b,y⟩
  · exact ⟨_,y,by linarith only [v,(s.coarse j).pos]⟩
  have p := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by norm_num) (s.coarse i).pos) u)
    (S.positive_r _ m).le
  have r := mul_le_mul_of_nonneg_right (Dial.same m l b) p.le
  refine ⟨_,y,?_⟩
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^21)]
  apply max_le <;> linarith only [u,v,r,(s.coarse i).pos,(s.coarse j).pos]

theorem Pairwise.paid (a : Pairwise a₁) (sub : I ⊆ S.M)
    (x : a₁.board.near e x₀ y₀) (u : Large s α x₀.val) (v : Large s α y₀.val) :
    Paid s e x₀.val y₀.val (S.r y₀.val * (2*α)) := by
  apply precise_paid (sub x₀.property) (sub y₀.property) u v
  rcases x with z|z
  · exact a x₀.property y₀.property z _
  exact .inl (coarse (sub x₀.property) (sub y₀.property)
    (a₁.coarse (e:=e) x₀.property y₀.property z) _)

end
end Voronoi.Voyage
