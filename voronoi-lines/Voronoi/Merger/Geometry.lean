import Voronoi.Merger.Cost

/-!
# The spatial scale controls both short contacts
-/

namespace Voronoi.Merger

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}
open Pupil
variable {U₀ : Finset S.label → g.Cell}
variable {key : Finset S.label → Inset.Key s} {t : Finset S.label → Tag g}
variable {b₁ C₁ : ℕ}

namespace Rows
variable (c : Rows s I g U₀ rep)
include c

omit c in
theorem positive (i : Finset S.label) : 0 < scale s (rep i) := (s.fine (rep i)).pos

theorem limit (mi : i ∈ I) : 10^20 * scale s (rep i) ≤ S.d i :=
  (mul_le_mul_of_nonneg_left (c.small _ mi) (by norm_num : (0:ℝ) ≤ 10^20)).trans
    (s.low (c.valid mi)).1

theorem length (mi : i ∈ I) : f.len i < 16 * scale s (rep i) := by
  have v : (s.bottom i).radius ≤ scale s (rep i) := s.net.f.grow (Node.higher (c.inside mi))
  rw [s.bot (c.valid mi)] at v
  have h := Ticks.upper (f.len i)
  rw [Ticks.succ] at h
  exact h.trans_le (mul_le_mul_of_nonneg_left v (by norm_num))

theorem contact (mi : i ∈ I) (e) :
    dist (s.fine (rep i)).center (point f e i) ≤ 18*scale s (rep i) := by
  have x : dist (s.fine (rep i)).center (f.pos i) ≤ 2*scale s (rep i) :=
    s.near (c.valid mi) (c.contains mi)
  linarith only [x,c.length mi,Dial.difference f e i,
    dist_triangle_right (s.fine (rep i)).center (point f e i) (f.pos i)]

theorem move (mi : i ∈ I) (mj : j ∈ I) (z : rep i = rep j) (e) :
    dist (point f e i) (point f e j) ≤ 36*scale s (rep j) := by
  have v := c.contact mi e
  rw [z] at v
  linarith only [v,c.contact mj e,
    dist_triangle_left (point f e i) (point f e j) (s.fine (rep j)).center]

theorem near (a : Bool → Finset S.label → Tag g) : Voyage.Near (plan s I rep a) := by
  intro i mi j mj h e
  linarith only [c.move mi mj (Pupil.short.mp h).2 e,c.limit mj,S.positive_d _ (c.valid mj)]

end Rows

end
end Voronoi.Merger
