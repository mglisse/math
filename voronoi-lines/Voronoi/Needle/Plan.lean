import Voronoi.Needle.Prices

/-!
# The precise remaining task for the class construction
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
variable {depth₀ : ℕ}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Powers Tickets
variable {R₀ : Trio (Finset S.label) S.label}

/-- All input conditions are geometric. The single-band and
travel estimates use the same common numerical price as the graph
tests that will be constructed on these marks. -/
def Plan (c J A K : ℝ) (n h N : ℕ) :=
  ∀ {S : Sample R3 χ} {a t R}, levels S.n = h → Data S c J A K n a t R →
    Prices S t R N → Sight.Select S.M N (Double.Class h N)

theorem planned (p : Uniform (Plan (χ:=χ) c J A K n) (Agreement.Bound depth₀)) :
    Selected (χ:=χ) depth₀ (Input c J A K n) := by
  obtain ⟨f,s,y⟩ := p.and (prices_at (χ:=χ) depth₀)
  refine ⟨f,f,s,s,?_⟩
  rintro S ⟨a,t,R,v⟩
  obtain ⟨b,h⟩ := y (levels S.n) _ le_rfl
  exact b rfl v (h rfl v.roles v.group.toMeasurements)

theorem result (V : Motion χ)
    (pv : Agreement.Bound depth₀ (V.price V.need)) (pz : Agreement.Bound depth₀ P.labels)
    (p : Rising.Units P c ε η J 1)
    (a : 0 < A) (k : 2 ≤ K) (l : 1 ≤ n) (v : Uniform (Plan (χ:=χ) c J A K n) (Agreement.Bound depth₀)) :
    Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  sufficient V pv pz p a k l (planned v)

/-- J can be required to exceed a prescribed constant, and c can
be made small before fixing the final aspect-ratio cutoff. -/
theorem units (P : Angles χ) (h : 1 ≤ K) :
    ∃ c ε η J, Rising.Units P c ε η J 1 ∧ K ≤ J ∧ K*c ≤ 1 := by
  let L := max K (K/Rising.base P)
  have pl : 1 ≤ L := h.trans (le_max_left ..)
  obtain ⟨c,ε,η,J,g⟩ := Rising.units P pl
  have high : K ≤ Rising.base P*L :=
    (div_le_iff₀' (Rising.positive P)).mp (le_max_right ..)
  exact ⟨c,ε,η,J,⟨g.toSetup,le_rfl,g.low,pl.trans g.banded,g.large,g.narrow,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pl (Rising.positive P).le)
      g.pos.le).trans g.room⟩,(le_max_left ..).trans g.banded,
    (mul_le_mul_of_nonneg_right high g.pos.le).trans g.room⟩

end
end Voronoi.Needle
