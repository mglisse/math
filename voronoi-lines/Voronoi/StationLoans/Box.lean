import Voronoi.StationSeries.Cost
import Voronoi.CourseBand.Loans
import Voronoi.Stations.Tasks

/-!
# All marks in a borrowed box are close on the assigned diameter
-/

namespace Voronoi.StationLoans

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows LocalKeys Tier Budget
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {p : Finset S.label → R3 × ℝ} {M₀ : Finset (Finset S.label)}
variable {T' : LocalKeys.Rows S.label Z n}

structure Loans (S : Sample R3 (some d)) (P₀ : Stations.Data S.label)
    (c ε η R : ℝ) : Prop extends Stations.Plan S c ε η R P₀ where
  lower : ∀ i ∈ S.M, P₀.size i ≤ P₀.diam i
  tiny : ∀ i ∈ S.M, S.d i ≤ (η/100000)*P₀.size i

theorem Loans.sub (v : Loans S P₀ c ε η R) (u : M₀ ⊆ S.M) :
    Loans (S.within M₀ u) P₀ c ε η R :=
  ⟨v.toPlan.sub u,fun _ m => v.lower _ (u m),fun _ m => v.tiny _ (u m)⟩

theorem Loans.box (v : Loans S P₀ c ε η R) (cfg : Setup d b J H G δ)
    (err : 10*η*H ≤ 1) (key : RadialKeys.Keys S P₀.size η B p)
    (same : ∀ i ∈ S.M, ∀ j ∈ S.M, p i = p j) : CourseBand.Box S P₀.diam H := by
  have sm (i) (m : i ∈ S.M) : S.d i ≤ η*P₀.size i := by
    linarith only [v.tiny i m,mul_pos v.setup.ph (v.ps m)]
  have t := CourseBand.narrow (by linarith only [cfg.big]) v.setup.ph err key same sm
  exact ⟨fun _ m _ u _ l _ h _ a => (t.near _ m _ u _ l _ h _ a).trans (v.lower _ a),
    fun _ m _ u => (t.small _ m _ u).trans (v.lower _ u)⟩

end
end Voronoi.StationLoans
