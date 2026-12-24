import Voronoi.Inset.Book

/-!
# Short and long lists for an angular traversal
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

/-- The order on the short pair includes the fine name. Each direction
is attached to the original mark that supplied it. -/
structure Lists (s : Scene f) (I : Finset (Finset S.label))
    (key : Finset S.label → Key s) (K₀ L₀ : ℕ) : Prop where
  names : Book s I key K₀
  near : Condense.Prepared f I (row f key) L₀
  far : ∀ e, Condense.Prepared f I (Condense.long s e) L₀

theorem normals (b : Agreement.Bound (depth₀+1) p.angles.labels) :
    ∃ u, Agreement.Bound depth₀ u ∧
      ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f}
        {I : Finset (Finset S.label)} {zone K₀ n},
      Listed s I zone K₀ n → zone ≠ .low →
        ∃ key, Lists s I key K₀ (K₀*u (levels S.n)) := by
  obtain ⟨v,a,q⟩ := short b
  obtain ⟨u,h,r⟩ := Condense.lists χ depth₀
  refine ⟨_,a.add h,?_⟩
  intro S f s I zone K₀ n c d
  obtain ⟨key,y⟩ := book c d
  exact ⟨key,y,enlarge (q c y) (Nat.mul_le_mul_left _ (Nat.le_add_right ..)),
    fun e => enlarge (r c e) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))⟩

end
end Voronoi.Inset
