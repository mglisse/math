import Voronoi.Hinge.Schedule

/-!
# A bounded family of pole choices per vertex copy
-/

namespace Voronoi.Hinge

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
variable {names : ι × ι → Tape.Row s β₁ Unit}
variable {t : Fin m → Fin h} {y₁ : ℝ} {a : Annuli m K}
variable {u₁ v₁ : Fin h} {H₀ B₀ : ℕ} {S₀ : Finset S.label → ℝ}
open Departure

structure Band (f : Model S p) (zone : Zone) (b : Frame R3)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (r₀ : Fin h → ι × ι → I) (u : Fin h)
    (t : Fin m → Fin h) (a : Annuli m K) (y₁ : ℝ) : Prop
    extends Rack f zone b E₀ L₁ r₀ where
  core : ∀ w ∈ E₀, dist (time f b (r₀ u w).val) y₁ ≤ a.core
  start : ∀ w ∈ E₀, dist (stamp f zone b (r₀ u w).val) y₁ ≤ a.core
  range : ∀ i, ∀ w ∈ E₀,
    dist (time f b (r₀ (t i) w).val) y₁ ∈ Set.Icc (a.lo i) (a.hi i)
  order : StrictMono t ∨ StrictAnti t
  diff : ∀ i, t i ≠ u

theorem band (d : Clock s I zone b ε K₀ n) (q₀ : Rack f zone b E₀ L₁ r₀)
    (n₁ : E₀.Nonempty) (p₁ : 1 < K) (l : Spacing.steps K m ≤ h) :
    ∃ (u : Fin h) (t : Fin m → Fin h) (a : Annuli m K) (y₁ : ℝ),
      Band f zone b E₀ L₁ r₀ u t a y₁ := by
  obtain ⟨u,t,a,y,x,z⟩ := Spacing.select (q₀.order d n₁) p₁ l
  exact ⟨u,t,a,y,q₀,fun _ h => x.core _ (member f zone b r₀ u h).2,
    fun _ h => x.core _ (member f zone b r₀ u h).1,
    fun i _ h => x.range i _ (member f zone b r₀ _ h).2,z,x.diff (q₀.order d n₁) p₁⟩

namespace Band
variable (q₀ : Band f zone b E₀ L₁ r₀ u t a y₁)
include q₀

theorem widths (d : Clock s I zone b ε K₀ n) (p₁ : a₀ ∈ E₀) :
    Pointer.width f zone (r₀ u a₀).val ≤ 2*a.core := by
  have x := q₀.core _ p₁
  have y := q₀.start _ p₁
  rw [Real.dist_eq,time] at x
  rw [Real.dist_eq] at y
  linarith only [(d.window (r₀ u a₀).property false).1,(abs_le.mp x).2,(abs_le.mp y).1]

theorem incident (d : Clock s I zone b ε K₀ n) :
    ContactOrder.incident E₀ (fun w => pole f false (r₀ u w).val) (1*(32*a.core)) := by
  intro o A p B q z
  have v := q₀.side u p o
  rw [z] at v
  have x := common d.aim.caps (d.mem (r₀ u A).property) (d.mem (r₀ u B).property) v
    (q₀.side u q o) f zone
  rw [one_mul,dist_eq_norm]
  change delta f false (r₀ u A).val (r₀ u B).val ≤ _
  linarith only [x,q₀.widths d p,q₀.widths d q,a.core_pos,q₀.core _ p,q₀.core _ q,
    dist_triangle_right (time f b (r₀ u A).val) (time f b (r₀ u B).val) y₁]

end Band

end
end Voronoi.Hinge
