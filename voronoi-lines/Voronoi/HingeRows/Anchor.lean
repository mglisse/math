import Voronoi.HingeRows.Larger

/-!
# A common pole on a patch
-/

namespace Voronoi.HingeRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Hinge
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
variable {d' : Annuli m space}

theorem chart (g₀ : Tripod.Tools p)
    (d : Clock s I zone b ε K₀ n) {a : Annuli m spacing}
    (z : Band f zone b E₀ L₁ r₀ u t a y₁) (y : V₀ ⊆ E₀)
    (p₀ : LocalForks.Patch V₀) :
    ∃ c, Chart f zone b V₀ L₁ (r₀ ∘ t) c := by
  obtain ⟨A,h⟩ := p₀.some
  obtain ⟨c,q⟩ := Tripod.focus f (d.mem (r₀ u A).property)
  refine ⟨c,Anchor.chart (a₀:=A) (u:=u) (d':=expand a) (y₁:=y₁) ?_ d g₀⟩
  refine ⟨enlarge z y,h,q,?_⟩
  intro B k
  obtain ⟨C,j,D,l,⟨a₁,x⟩,⟨a₂,v⟩,⟨a₃,w⟩⟩ := LocalTrials.three p₀ k h
  let r (B : ι × ι) := pole f false (r₀ u B).val
  rw [Kite.angle,q.pole_eq,←dist_eq_norm]
  change dist (r B) (r A) ≤ 32*(4*a.core)
  have m := z.incident d
  linarith only [m a₁ _ (y k) _ (y j) x,m a₂ _ (y j) _ (y l) v,
    m a₃ _ (y l) _ (y h) w,a.core_pos,dist_triangle (r B) (r C) (r A),
    dist_triangle (r C) (r D) (r A)]

end
end Voronoi.HingeRows
