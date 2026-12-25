import Voronoi.TravelRate.Distance

/-!
# Two sufficient conditions on a labeled graph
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

def Common (S : Sample R3 χ) (F : S.label → S.label → Prop) (n : ℕ) :=
  ∃ (R : Ribbon.Rows S F n) (D : Fin n → Edges F → ℝ),
    ∃ U σ r r', SetUp S σ F R D ∧ Cap S U ∧ σ false = σ true ∧ RoleGraph S F r r'

def Tested (S : Sample R3 χ) (F : S.label → S.label → Prop) (b : ℕ) :=
  (∃ n, b ≤ n ∧ LocalPlanes.Patch S F n (11*LocalTravel.rounds S.n+1)) ∨
  (∃ n, b ≤ n ∧ Common S F n)

theorem weighted (paths : LinearSlice.Paths m) (t : Tested S F b)
    (many : LocalTravel.count χ m S.n + LocalTravel.need χ m S.n ≤ b)
    (sub : ∀ e ∈ E, F e.1 e.2) : Timeline.Cheap E (Orders.density (LocalTravel.cost χ m S.n)) := by
  rcases t with ⟨n,l,p⟩|⟨n,l,R,D,U,σ,r,r',p,h,u,a⟩
  · exact local_planes paths p (by omega) sub
  exact local_planes paths (patch p h u a (show LocalTravel.need χ m S.n ≤ n by omega)) le_rfl sub

end
end Voronoi.TravelRate
