import Voronoi.Kite.Turn

/-!
# One of the bracketing observations precedes the middle one in scalar time
-/

namespace Voronoi.Kite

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

def Flight (f : Model S p) (zone : Zone) (b : Frame R3) (E₀ : Finset (ι × ι))
    (r₀ : Fin h → ι × ι → I) :=
  ∀ u v w : Fin h, u < v → v < w → ∀ a ∈ E₀, ∀ c ∈ E₀,
    Ahead f zone b (r₀ u c).val (r₀ v a).val ∨ Ahead f zone b (r₀ w c).val (r₀ v a).val

theorem scalar (d : Clock s I zone b ε K₀ n)
    (j' : Screen s I e E₀ L₁ name M r₀ c (orient ε e)) (t : Flight f zone b E₀ r₀) :
    Shift s e E₀ L₁ r₀ := by
  intro u v w uv vw a p z q g
  have m := j'.toward u v z q a p g.symm
  have l := j'.toward w v z q a p g.symm
  have j := j'.near u z q
  have k := j'.near w z q
  rw [←g] at m l j k
  rcases t u v w uv vw a p z q with r|r
  · exact fun h => reverse_scalar d (r₀ v a).property (r₀ u z).property (r₀ u z).property
      (j'.near v a p) j j rfl r (sense_abs _) h
      (j'.toward v u a p z q g) (j'.toward v u a p z q g) m
  exact fun h => reverse_scalar d (r₀ v a).property (r₀ u z).property (r₀ w z).property
    (j'.near v a p) j k (j'.cell u w z q z q rfl) r (sense_abs _) h
    (j'.toward v u a p z q g) (j'.toward v w a p z q g) l

end
end Voronoi.Kite
