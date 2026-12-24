import Voronoi.Trials.Classes

/-!
# Counting groups in a measuring space
-/

namespace Voronoi.Trials

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry

theorem groups (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (pv : Current.Profile μ V) (leaf : Feasible 0 (fun _ => T) (Rate μ 2))
    (len : Rate μ 0 x) (sf : Rate μ 2 f) (R : ℝ) :
    Feasible 0 (fun q S => ∃ a : R3 → E, ∃ w z j,
      Tasks S a w T q (x (levels S.n)) f R ∧ Places S a w z j) (Rate μ 2) := by
  let K := 4000*max 1 R+1
  have g : 4000*max 1 R < K := lt_add_one _
  have b := Rates.rows pv.need len
  have costs := (b.exp 2).rise.mul ((pv.cap (fun h => (V h).need)).add sf)
  refine Span.spatial (E × ℝ) leaf (K:=K) (by unfold K; positivity) b costs ?_
  rintro q S rfl ⟨a,w,z,j,t,p⟩
  refine ⟨reprPt a w z j,fun _ hi A => p.tally hi t g (V _) (Nat.lt_succ_self _) A,?_⟩
  intro i hi
  have sub : (S.piece (reprPt a w z j) i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  obtain ⟨y,hy,l⟩ := p.contact _ (p.groups.mem _ hi)
  obtain ⟨band,e⟩ := p.leaf hi
  rw [l] at e
  exact t.terminal _ (p.groups.mem _ hi) _ hy _ sub band e

end
end Voronoi.Trials
