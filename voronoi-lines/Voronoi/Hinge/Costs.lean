import Voronoi.Hinge.Choose

/-!
# Testing the long rows against the central frame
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
variable {d' : Annuli m space}

theorem toward (d : Slabs.Hub s I zone b ε K₀ n q)
    (r' : Trial (rows s I zone b q) (some e) E₀ M names L₁ ref r₀)
    (l : u < v) (y : w < u) (p₁ : a₀ ∈ E₀) (p₂ : c₀ ∈ E₀)
    (z : a₀.1 = c₀.1) (j : Fin h) :
    Rail.Toward s (L₁ a₀.1) (r₀ w a₀).val (r₀ j c₀).val (orient ε e) := by
  have t := Rail.room r' l p₁ p₂ false z (by rfl : Suffix.axis (some e) false = some e)
  exact Rail.toward_scalar d (r₀ w a₀).property (r₀ j c₀).property
    (Rail.near r' p₁ w) ((congrArg L₁ z).trans (Rail.near r' p₂ j))
    ((Rail.pair r' p₁ w).trans (Rail.pair r' p₁ u).symm)
    (Rail.cell r' p₁ p₁ rfl w u) (strict r' y p₁ p₁) t (Rail.cell r' p₂ p₂ rfl j v)

theorem screen (g₀ : Tripod.Tools p)
    (d : Slabs.Hub s I zone b ε K₀ n q)
    (r' : Trial (rows s I zone b q) (some e) E₀ M names L₁ ref r₀)
    (y : Reserve t) (z : Chart f zone b E₀ L₁ (r₀ ∘ t) c) :
    Kite.Screen s I e E₀ L₁ names M (r₀ ∘ t) c (orient ε e) := by
  obtain ⟨u,v,l,w⟩ := y
  have k : Kite.Table s I e E₀ L₁ names M (r₀ ∘ t) :=
    Kite.picked r' d.mem (Kite.named r') (fun i _ => t i)
  apply k.screen (Pointer.unit d.aim.sign e) (z.table e) (z.tilt e)
  · exact fun i _ p => z.room g₀ d.mem e i p
  intro i j A p C q h
  exact toward d r' l (w i) p q h (t j)

theorem cheap [Fintype ι] (g₀ : Tripod.Tools p)
    (pack : Spatial.Packing R3 (1+1) B₀) (d : Slabs.Hub s I zone b ε K₀ n q)
    (r' : Trial (rows s I zone b q) (some e) E₀ M names L₁ ref r₀)
    (l : steps (Kite.length χ) ≤ h) :
    Cheap E₀ (cost B₀ (Kite.cost χ M (Kite.length χ))) := by
  apply choose g₀ pack d.toClock r' (gaps d.toClock q e) l
  intro F sub _ t y c z
  exact Kite.scalar_bound d.toClock
    (screen g₀ d (Rail.sub r' (OrderIso.refl _).toOrderEmbedding sub) y z) z.flight le_rfl

end
end Voronoi.Hinge
