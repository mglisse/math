import Voronoi.Tripod.Levels

/-!
# Cutting all the paths at the first penultimate observation
-/

namespace Voronoi.Tripod

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
variable {d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a}
variable {names : ι × ι → Tape.Row s β₁ (Iris.Tag g)}
variable {j₂ j₃ : Fin h} {B₀ : ℕ}

def regionAt (g : Canopy.Net R3) (f : Model S p) (x₀ y₀ : I) :=
  Iris.region g f (level f x₀.val) y₀.val

def code (g : Canopy.Net R3) (f : Model S p) (x₀ : I) (r₀ : Fin h → ι × ι → I) (u : Fin h)
    (w : ι × ι) := regionAt g f x₀ (r₀ u w)

structure Cluster (g : Canopy.Net R3) (f : Model S p) (E₀ : Finset (ι × ι))
    (r₀ : Fin h → ι × ι → I) (u : Fin h) (x₀ y₀ : I) : Prop where
  start : ∀ w, w < u → ∀ e ∈ E₀, clock I f (r₀ w e) < clock I f x₀
  stop : ∀ e ∈ E₀, clock I f x₀ ≤ clock I f (r₀ u e)
  one : ∀ e ∈ E₀, code g f x₀ r₀ u e = regionAt g f x₀ y₀

theorem linked (d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a) (o : Option Bool) :
    Linked f g ((Pupil.plan s I r a).board.link o) := by
  cases o
  · exact d₀.long.far r
  exact d₀.linked _

theorem fixed (d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a)
    (t : Trial (Pupil.plan s I r a) o₀ E₀ M names L₁ ref r₀) (u : Fin h)
    (x₀ : I) (p₁ : ∀ w ∈ E₀, clock I f x₀ ≤ clock I f (r₀ u w)) (d : Bool) (x : ι) :
    (values E₀ (code g f x₀ r₀ u) d x).card ≤ 1 := by
  refine le_trans (b:=({regionAt g f x₀ (ref x)} : Finset g.Cell).card)
    (card_le_card ?_) (by simp)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨m,rfl⟩ := mem_filter.mp hw
  rw [mem_singleton]
  exact Iris.path (linked d₀ _) x₀.property
    (Suffix.lower (t.linked u _ m d).2 (p₁ _ m))

theorem cluster [Fintype ι] (d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a)
    (t : Trial (Pupil.plan s I r a) o₀ E₀ M names L₁ ref r₀) (u : Fin h)
    (q : ∀ V ⊆ E₀, ∀ x₀ y₀, Cluster g f V r₀ u x₀ y₀ → Cheap V B₀) :
    Cheap E₀ (B₀*2) := by
  rcases E₀.eq_empty_or_nonempty with l|l
  · subst E₀
    intro w
    simp
  obtain ⟨v,hv,mv⟩ := exists_min_image E₀ (fun v => clock I f (r₀ u v)) l
  let x₀ := r₀ u v
  apply by_code (code g f x₀ r₀ u) (fixed d₀ t u x₀ mv)
  intro V sub nn eq
  obtain ⟨w,hw⟩ := nn
  exact q V sub x₀ (r₀ u w) ⟨fun _ a _ h => t.later _ _ a _ (sub h) v hv,
    fun _ h => mv _ (sub h),fun _ h => eq _ h _ hw⟩

end
end Voronoi.Tripod
