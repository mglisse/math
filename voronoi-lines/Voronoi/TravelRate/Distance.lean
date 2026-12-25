import Voronoi.TravelRate.Fees

/-!
# Uniform density for graph neighborhoods of logarithmic star radius
-/

namespace Voronoi.TravelRate

open Finset Exponent Exponent.Count Nearest Travel Synchrony LocalTravel Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m k l h J q : ℕ} {E : Finset (S.label × S.label)}
variable {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ}
variable {f g : ℕ → ℕ} {μ : Basis}

open LocalPlanes

theorem shrink (p : Patch S F b k) (v : l ≤ b) : Patch S F l k := by
  obtain ⟨A,u,a⟩ := p
  refine ⟨A,u,?_⟩
  intro N v₀ g
  obtain ⟨D,r,r',t⟩ := a N v₀ g
  refine ⟨fun e i => D e (i.castLE v),r,r',t.roles,?_,fun _ y _ => t.hit _ y _,?_⟩
  · intro e y
    rw [t.swap e y]
  intro z y i j o
  exact t.sep z y (show i.castLE v < j.castLE v from o)

theorem local_planes (paths : LinearSlice.Paths m)
    (p : Patch S F b (11*LocalTravel.rounds S.n+1))
    (many : LocalTravel.count χ m S.n ≤ b) (sub : ∀ e ∈ E, F e.1 e.2) :
    Timeline.Cheap E (Orders.density (LocalTravel.cost χ m S.n)) := by
  have t := LocalPlanes.sparse (q:=Budget.levels S.n) (shrink p many) paths le_rfl
    (by change Towers.logStar S.n+2 ≤ Towers.logStar S.n+3; omega)
  exact Orders.cheap t S.rank_size sub

end
end Voronoi.TravelRate
