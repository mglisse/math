import Voronoi.Tripod.Picks

/-!
# From one angular cluster to a weighted graph bound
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

namespace Cluster
variable {y : Picks l₀ h}
variable (cl : Cluster g f E₀ r₀ y.cut x₀ y₀)
variable (d : Pupil.Team s I b ε n m L₀ g Q₁ r a)
variable (t : Trial (Pupil.plan s I r a) (some e) E₀ M names L₁ ref r₀)
include cl d t

theorem screen (g₀ : Tools p) (z : Focus f c y₀.val) (gap : Space m) :
    Kite.Screen s I e E₀ L₁ names M (picked r₀ y) c (orient ε e) := by
  obtain ⟨i,j,l,l'⟩ := y.room
  have v₀ : Kite.Table s I e E₀ L₁ names M (picked r₀ y) :=
    Kite.picked t d.mem (cl.named d t l l') (fun i _ => y.left i)
  apply v₀.screen (Pointer.unit d.aim.sign e) (cl.table d t g₀ z gap)
  · intro j A p C q
    have hh := f.roles.long (d.mem (r₀ y.cut C).property) e
    rw [Rail.near t q y.cut,Rail.far t q y.cut]
    exact ⟨cl.tilt d t g₀ z gap p q (y.step j) (y.before j) _ hh.left,
      cl.tilt d t g₀ z gap p q (y.step j) (y.before j) _ hh.right⟩
  · intro j A p
    exact (cl.turn d t g₀ z p (y.step j) (y.before j)).space
  intro i j A p C q eq
  exact cl.toward d t g₀ z p q (y.step i) (y.before i) y.next eq (y.left j)

theorem cheap [Fintype ι] (g₀ : Tools p) (gap : Space m) (l : Kite.length χ ≤ l₀) :
    Cheap E₀ (Kite.cost χ M l₀) := by
  obtain ⟨c,z⟩ := focus f (d.mem y₀.property)
  refine Kite.angular_bound d.toData d.aim (cl.screen d t g₀ z gap) ?_ l
  intro i A h
  exact ((cl.turn d t g₀ z h (y.step i) (y.before i)).ready
    (d.mem (r₀ (y.left i) A).property)).top

end Cluster

end
end Voronoi.Tripod
