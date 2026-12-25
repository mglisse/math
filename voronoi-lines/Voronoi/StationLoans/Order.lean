import Voronoi.StationLoans.Sign

/-!
# The height order in a fiber of the spatial position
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

variable (cfg : Setup d b J H G δ) (pc : c ≤ δ) (v₀ : Loans S P₀ c ε η R)

include cfg pc v₀

theorem ordered (box : CourseBand.Box S P₀.diam H) (h L : ℕ) :
    BandKeys.Test S.M (Guard.band S) h L (length b) (cost b J L) := by
  intro Z β _ V E T _ p s
  exact signs cfg pc v₀ (TurnKeys.seen p) box s

theorem inside (err : 10*η*H ≤ 1) (key : RadialKeys.Keys S P₀.size η B p) (I : Finset S.label)
    (h L : ℕ) (g : 8 ≤ K) :
    Realizes (Overlay.fiber S.M p I) (Guard.band S) R3 h L (length b) (cost b J L) K := by
  letI : DecidableEq (R3 × ℝ) := fun _ _ => Classical.propDecidable _
  have sub : Overlay.fiber S.M p I ⊆ S.M := filter_subset _ _
  have u := v₀.sub sub
  have v := u.box cfg err (CourseBand.sub key sub)
    (fun _ m _ l => (mem_filter.mp m).2.trans (mem_filter.mp l).2.symm)
  exact BandKeys.place (ordered cfg pc u v h L) g

end
end Voronoi.StationLoans
