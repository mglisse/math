import Voronoi.Tripod.Panel

/-!
# The angular test on both long roles
-/

namespace Voronoi.Tripod

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {A₀ : ℤ} {Q₁ : Finset S.label → R3} {r : Finset S.label → β₁}
variable {a : Bool → Finset S.label → Iris.Tag g}
open Departure
open Iris
variable {names : ι × ι → Tape.Row s β₁ (Iris.Tag g)}
variable {j₂ j₃ : Fin h} {B₀ : ℕ}

def steps (χ : Option ℕ) := 2*Kite.length χ+4
def cost (χ : Option ℕ) := Kite.cost χ Joint.copies (Kite.length χ)*2

theorem test (g₀ : Tools p) (gap : Space m) (l : steps χ ≤ h) (z : cost χ ≤ B₀)
    (d : Pupil.Team s I b ε n m L₀ g Q₁ r a) (e : Bool) :
    (Pupil.plan s I r a).Test (some e) h B₀ := by
  intro ι _ E₀ names L₁ ref r₀ t
  let y := picks (Kite.length χ) h l
  have b : Cheap E₀ (cost χ) := by
    apply cluster d t y.cut
    intro V sub x₀ y₀ cl
    exact cl.cheap (y:=y) d (Rail.sub t (OrderIso.refl _).toOrderEmbedding sub) g₀ gap le_rfl
  exact fun v => (b v).trans (Nat.mul_le_mul_right _ z)

theorem angular (g₀ : Tools p) (gap : Space m)
    (l : steps χ ≤ h) (z : cost χ ≤ B₀) (n₀ : ℕ) :
    Pupil.LongTest p m n₀ h B₀ := by
  intro S f s I b ε n L₀ g q β₁ r a _ d
  exact test g₀ gap l z d

end
end Voronoi.Tripod
