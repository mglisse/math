import Voronoi.StationSeries.Window

/-!
# The pinned first contact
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

variable (cfg : Setup d b J H G δ) (pc : c ≤ δ) (plan : Stations.Plan S c ε η R P₀)
include cfg pc plan

theorem direct {U : Table S Z (steps b)} (r : Series U V E L P₀.size Y H)
    (pin : ∀ e ∈ E, ∀ i, Stays U P₀.size Y H e i false)
    (same : ∀ e ∈ E, ∀ i, P₀.code (U.X i e) (U.l e).1 = τ) :
    ThinAt V E (StationSlots.price b J L) := by
  obtain ⟨t,a,h⟩ := ShortCore.sample (b:=StationSlots.needed b) (k:=5)
  have f : Fixed U V E L P₀ Y c ε η R H τ := ⟨r,plan,cfg.big,same,pin⟩
  exact StationSlots.divide cfg pc (f.window a) (f.jumps h) le_rfl

def Side (T : Table S Z n) (P₀ : Stations.Data S.label) (Y : Z → R3) (H : ℝ)
    (e : Z) (i : Fin n) (a : Bool × Bool) :=
  Stays T P₀.size Y H e i a.1 ∧ P₀.code (T.X i e) (T.label e a.1) = a.2

end
end Voronoi.StationSeries
