import Voronoi.Tripod.Rows

/-!
# The measured angle controls every arrival on a later path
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
variable (cl : Cluster g f E₀ r₀ u x₀ y₀)
variable (d : Pupil.Team s I b ε n m L₀ g Q₁ r a)
variable (t : Trial (Pupil.plan s I r a) (some e) E₀ M names L₁ ref r₀)
include cl d t

omit t in
theorem arrival (z : Focus f c y₀.val) (p₁ : a₀ ∈ E₀)
    (v : Voyage.Room (Pupil.plan s I r a) e (r₀ u a₀) z₀) :
    theta f z₀.val ≤ 1000*theta f x₀.val ∧
      Kite.angle f e c z₀.val ≤ 10^45*theta f x₀.val := by
  obtain ⟨l,w⟩ := d.record v
  have y := cl.close d.grid z p₁
  have i := d.grid.within x₀.property (r₀ u a₀).property (cl.stop _ p₁)
  have f₁ := tp f (d.mem x₀.property)
  rw [Dial.flip] at w
  refine ⟨by linarith only [i,l,f₁],?_⟩
  linarith only [y,i,f₁,l,w,triangle' f false c z₀.val (r₀ u a₀).val,
    change f (d.mem z₀.property) e c]

theorem toward (g₀ : Tools p) (z : Focus f c y₀.val) (p₁ : a₀ ∈ E₀)
    (p₂ : c₀ ∈ E₀) (l : w < v) (l' : v < u) (l'' : u < j₂)
    (x : a₀.1 = c₀.1) (j₃ : Fin h) :
    Toward s (L₁ a₀.1) (r₀ w a₀).val (r₀ j₃ c₀).val (orient ε e) := by
  have b := cl.turn d t g₀ z p₁ l l'
  have step := Rail.room t l'' p₁ p₂ false x (by rfl : Suffix.axis (some e) false = some e)
  refine Rail.toward_stable d.toData d.aim (r₀ w a₀).property (r₀ j₃ c₀).property
    (Rail.near t p₁ w) ((congrArg L₁ x).trans (Rail.near t p₂ j₃))
    ((Rail.near t p₁ w).symm.trans (Rail.near t p₁ u))
    (Rail.cell t p₁ p₁ rfl w u) (Rail.cell t p₂ p₂ rfl j₃ j₂)
    (b.ready (d.mem (r₀ w a₀).property)) d.travel ?_ step
  intro k v₀
  obtain ⟨f₁,f₂⟩ := cl.arrival d z p₁ v₀
  exact b.arrive d.grid g₀ (r₀ v a₀).property x₀.property k.property (cl.start _ l' _ p₁) f₁ f₂

end Cluster

end
end Voronoi.Tripod
