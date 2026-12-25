import Voronoi.StationLoans.Order

/-!
# A combined position for all borrowers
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

abbrev Space := (R3 × ℝ) × R3

variable (cfg : Setup d b J H G δ) (pc : c ≤ δ) (v₀ : Loans S P₀ c ε η R)
include cfg pc v₀

theorem position_of (err : 10*η*H ≤ 1) (key : RadialKeys.Keys S P₀.size η B p)
    (t : Test S.M p h L n k K) :
    Realizes S.M (Guard.band S) Space h L (length b+n) (cost b J L+k) (max 8 K) := by
  have g : 8 ≤ max 8 K := le_max_left ..
  exact Test.refine (t.gap (le_max_right ..)) (by linarith only [g]) (Nat.succ_pos _)
    (fun I _ => inside cfg pc v₀ err key I h L g)

end
end Voronoi.StationLoans
