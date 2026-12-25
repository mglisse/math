import Voronoi.StationLoans.Position

/-!
# Single exponential cost on borrowed marks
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

theorem price (cfg : Setup d b J H G δ) (pc : c ≤ δ) (s : Breadth.Setup c ε η R)
    (err : 10*η*H ≤ 1) :
    Guard.Bound (χ:=some d) (Stations.Borrowers c ε η R) (Rate .height 1) := by
  obtain ⟨L,h⟩ := LocalMount.price d Space
  obtain ⟨K,_,x,y,u,v,test⟩ := StationSeries.price (ε:=ε) (R:=R) cfg pc s.ph s.hc L
  have g : 1 ≤ max 8 K := le_trans (by norm_num) (le_max_left ..)
  obtain ⟨f,s,r⟩ := h g ((Rate.const (length b)).add u) ((Rate.const (cost b J L)).add v)
  refine ⟨f,s,?_⟩
  rintro S ⟨P₀,plan,high,tiny⟩
  obtain ⟨p,key,z⟩ := test (levels S.n) S plan
  exact r S (position_of cfg pc ⟨plan,high,tiny⟩ err key z)

end
end Voronoi.StationLoans
