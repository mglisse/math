import Voronoi.Rim.Scale

/-!
# An observation with enough space at its own scale
-/

namespace Voronoi.Rim

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T W K M R ρ κ η J L : ℝ}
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
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}

/-- The order on the far directions uses ε. The sign of a reading
on the short pair can be chosen independently. -/
structure Entry (s : Scene f) (e : Bool) (b : Frame R3) (ε A B α : ℝ)
    (i : Finset S.label) (x y : S.label) : Prop where
  mem : i ∈ S.M
  left : x = f.R.atEnd e i
  right : y = f.R.z i
  chosen : ε = Pointer.sense (sign f e i)
  cap : Framed b A (S.L x)
  axis : Framed b A (S.L y)
  aim : Aim b A B (normal S i x) α
  room : 10^7*size s i ≤ accuracy*(S.r i*α)

namespace Entry
variable (h : Entry s e b ε A B α i x y)
include h

theorem hit : S.Hit i x y := by
  rw [h.left,h.right]
  exact f.roles.long h.mem e

theorem span : S.d i ≤ size s i := (s.scale h.mem).le

theorem high : 10^7*size s i ≤ S.r i*α := h.room.trans
  (mul_le_of_le_one_left (mul_pos (S.positive_r _ h.mem) h.aim.pos).le
    (by linarith only [Bearing.small]))

theorem pair : f.R.long e i = (x,y) := by rw [h.left,h.right]; rfl

theorem long : Lever.Long (atMark h.mem h.hit.left) (S.L y) ε (S.d i) := by
  rcases h with ⟨m,rfl,rfl,rfl,_⟩
  exact Rim.long f e m

theorem sign_abs : |ε| = 1 := h.long.sign

theorem read_pos : 0 < ε * inner ℝ (normal S i x) (S.L y).u := h.long.positive

theorem color {A' B' ε' α' : ℝ} (t : Entry s e b ε' A' B' α' j z w) :
    S.color x = S.color z ∧ S.color y = S.color w := by
  rw [h.left,h.right,t.left,t.right]
  have v := f.data.same i h.mem j t.mem
  obtain ⟨p,q⟩ := Prod.mk.inj v
  obtain ⟨l,r⟩ := Prod.mk.inj q
  exact ⟨by cases e <;> assumption,r⟩

end Entry

end
end Voronoi.Rim
