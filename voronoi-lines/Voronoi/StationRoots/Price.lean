import Voronoi.StationRoots.Position

/-!
# The cost for all roots
-/

namespace Voronoi.StationRoots

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps LocalKeys Tier Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P' : Angles (some d)} {A₀ : NormalRows.Scheme d M ξ K}
variable {P₀ : Stations.Data S.label} {p : Finset S.label → R3 × ℝ}
variable {M₀ F₀ : Finset (Finset S.label)}
variable {a₀ t₀ g₀ : Finset S.label → ℝ} {root : Finset S.label → Finset S.label}

theorem price (A₀ : NormalRows.Scheme d M ξ K) (cfg : StationRows.Setup d b J H G δ)
    (pc : c ≤ δ) (s : Breadth.Setup c ε η R) :
    Guard.Bound (χ:=some d) (Roots M ξ c ε η R) (Rate .height 1) := by
  obtain ⟨L,h⟩ := LocalMount.price d StationLoans.Space
  obtain ⟨g,_,x,y,u,v,test⟩ := StationSeries.price (ε:=ε) (R:=R) cfg pc s.ph s.hc L
  have e : 1 ≤ max K g := A₀.sizes.one.trans (le_max_left ..)
  obtain ⟨f,s,r⟩ := h e ((NormalRows.poly A₀).add u) ((NormalRows.single A₀ L).add v)
  refine ⟨f,s,?_⟩
  rintro S ⟨P₀,plan,ranges⟩
  obtain ⟨p,key,z⟩ := test (levels S.n) S plan
  exact r S (position_of A₀ key z ranges)

end
end Voronoi.StationRoots
