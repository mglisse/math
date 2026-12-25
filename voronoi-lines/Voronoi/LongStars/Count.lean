import Voronoi.LongStars.Select

/-!
# Constant length for the long part of a mixed graph
-/

namespace Voronoi.LongStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {f : Frame R3}
variable {w : Finset S.label → ℝ} {code : Finset S.label → S.label → Bool}
variable {g : Chords.RayGrid} {P₀ : S.label × S.label → Prop}
variable {p : Setup d c R ε}

theorem long (z₀ : StarInputs.Setup S c B A K R D ε) (keys : StarInputs.Keys S name K)
    (plan : StarTurns.Plan S w p.δ f code) (e : Eligible S c B ε P₀)
    (h L : ℕ) :
    NamedPrice.ForPairs S name P₀ p.gap h L p.rows (p.cost L) := by
  intro Z β _ E V T Y _ sync s t q
  exact select (p:=p) z₀ keys plan s
    (fun _ m i => e (s.outer _ m i) (q _ m)) sync t

end
end Voronoi.LongStars
