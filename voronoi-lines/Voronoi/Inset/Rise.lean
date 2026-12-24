import Voronoi.Inset.Order

/-!
# Naming a fine cell by all the records below it
-/

namespace Voronoi.Inset

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Pointer Beacon
open Glint
variable {c₀ : Compass.Settings p}
variable {κ : Type} {key : Finset S.label → κ}

structure Book (s : Scene f) (I : Finset (Finset S.label))
    (key : Finset S.label → κ) (K₀ : ℕ) : Prop where
  mem : I ⊆ S.M
  share : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → key i = key j → s.fine i ≤ s.bottom j
  runs : ∀ w : s.Cell → ℕ, Branches.Traversal w → RunsOf I (w ∘ s.fine) f.R.short key
  cheap : units I f.R.short key ≤ 2*K₀

theorem Book.sub (b : Book s I key K₀) (j : J₁ ⊆ I) : Book s J₁ key K₀ :=
  ⟨j.trans b.mem,fun _ m _ n => b.share (j m) (j n),fun _ o => (b.runs _ o).sub j,
    (units_sub j _ _).trans b.cheap⟩

abbrev Key (s : Scene f) := Finset (s.Cell × Bool)

theorem book (c : Listed s I zone K₀ n) (l : zone ≠ .low) :
    ∃ key : Finset S.label → Key s, Book s I key K₀ := by
  obtain ⟨q,h,b⟩ := c.file l
  obtain ⟨D,a⟩ := Spatial.packing (R3 × ℝ) 32
  have t : Branches.Tree s.Cell (D*2) := Node.tree a
  have u (i) (m : i ∈ I) := (h i m).1
  refine ⟨Lanes.key I f.R.short q s.fine,c.mem,?_,fun _ o => Lanes.runs t o u f.R.short,
    (Lanes.cheap t u f.R.short).trans (Nat.mul_le_mul_left _ b)⟩
  intro i _ j mj x
  exact (Lanes.shared u mj x.symm).trans (h j mj).2

end
end Voronoi.Inset
