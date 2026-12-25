import Voronoi.StationSeries.Sample

/-!
# The station hypotheses from an increasing series
-/

namespace Voronoi.StationSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {w : Finset S.label → ℝ} {a₁ : Bool}

namespace Fixed
variable (p : Fixed T V E L P₀ Y c ε η R H τ)
include p

theorem window (g : ∀ i, 5 < (t i).val) :
    Window (T.pick t) V E L P₀ Y c ε η R H τ := by
  refine ⟨p.toSeen.pick t,p.plan.toBoard,p.big,fun _ m i => p.sign _ m (t i),
    ?_,fun _ _ h j => p.base h (g j),fun _ _ m _ u eq _ _ l => p.earlier m u eq (t.strictMono l)⟩
  intro e z h i j
  exact p.scale h (g j) (p.pin _ h.root (t i))

theorem jumps (g : ∀ ⦃i j⦄, i < j → (t i).val+5+1 < (t j).val) :
    StationSlots.Jumps (T.pick t) V E P₀ := by
  intro e z h i j l
  exact p.jump h (i:=t i) (j:=t j) (by have := g l; omega)

end Fixed

def steps (b : ℕ) := ShortCore.span (StationSlots.needed b) 5

theorem positive (b : ℕ) : 0 < steps b := Nat.succ_pos _

end
end Voronoi.StationSeries
