import Voronoi.Tripod.Path

/-!
# Reversing the ordered pairs of observation times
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

structure Picks (l₀ h : ℕ) where
  left : Fin l₀ → Fin h
  right : Fin l₀ → Fin h
  cut : Fin h
  last : Fin h
  room : ∃ w v, w < v ∧ v < cut
  step : ∀ i, left i < right i
  before : ∀ i, right i < cut
  next : cut < last
  reverse : ∀ ⦃i j⦄, i < j → right j < left i

def picks (l₀ h : ℕ) (g : 2*l₀+4 ≤ h) : Picks l₀ h where
  left i := ⟨2*(l₀-1-i.val),by omega⟩
  right i := ⟨2*(l₀-1-i.val)+1,by omega⟩
  cut := ⟨2*l₀+2,by omega⟩
  last := ⟨2*l₀+3,by omega⟩
  room := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp [Fin.lt_def],by simp [Fin.lt_def]⟩
  step := by intro i; simp [Fin.lt_def]
  before := by intro i; simp only [Fin.lt_def]; omega
  next := by simp [Fin.lt_def]
  reverse := by intro i j l; simp only [Fin.lt_def] at *; omega

def picked (r₀ : Fin h → ι × ι → I) (y : Picks l₀ h) := r₀ ∘ y.left

namespace Cluster
variable {y : Picks l₀ h}
variable (cl : Cluster g f E₀ r₀ y.cut x₀ y₀)
variable (d : Pupil.Team s I b ε n m L₀ g Q₁ r a)
variable (t : Trial (Pupil.plan s I r a) (some e) E₀ M names L₁ ref r₀)
include cl d t

theorem table (g₀ : Tools p) (z : Focus f c y₀.val) (gap : Space m) :
    Vane.Table E₀ (Kite.angles f e c (picked r₀ y)) := by
  refine ⟨fun i _ h => (cl.turn d t g₀ z h (y.step i) (y.before i)).pos
    (d.mem (r₀ (y.right i) _).property),fun _ _ _ => z.small (d.mem (r₀ _ _).property) e,?_⟩
  intro i j l A p B q
  exact (cl.turn d t g₀ z p (y.step i) (y.before i)).gap
    (cl.turn d t g₀ z q (y.step j) (y.before j)) d.grid gap
    (r₀ (y.left i) A).property (r₀ (y.right j) B).property
    (t.later _ _ (y.reverse l) _ q _ p)

end Cluster

end
end Voronoi.Tripod
