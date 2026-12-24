import Voronoi.AxisTests.Height

/-!
# Turning diameter gaps into height gaps
-/

namespace Voronoi.AxisTests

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
open Trials
variable {τ : ℝ}
open Nearby Guard
variable {p : Tuning P A H B K c M γ ρ}

theorem near (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (pd : 0 < δ) (tiny : δ ≤ 1/100) (low : 4*δ ≤ ρ) :
    Rule μ (χ:=χ) (4*K) γ ρ (fun S => Cluster A H γ S ∧ ByAxis (spanC B) H δ S) := by
  obtain ⟨b,f,l,s,t⟩ := height p pv pz
  refine ⟨max (max (4*K) (1/ρ)) (100000/ρ),b,f,l,s,?_⟩
  rintro h q S ⟨w,sm,N,z,a⟩ D sep
  have grow (u v) (lt : u < v) (i) (hi : i ∈ D.part u) (j) (hj : j ∈ D.part v) :
      K*S.Z N i < S.Z N j := by
    have d := D.gaps lt i hi j hj
    have f := (S.positive_d i (D.sub _ hi)).le
    refine p.pair_growth w z a pd tiny low (D.sub _ hi) (D.sub _ hj) ?_
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) f) d)
    rintro ⟨one,two,three,four⟩
    refine sep _ _ lt i hi j hj ⟨⟨w.good i (D.sub _ hi),w.good j (D.sub _ hj),
      one,two,three,four⟩,?_,w.foot _ (D.sub _ hj)⟩
    have e := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) f) d
    rw [div_mul_eq_mul_div] at e
    exact (div_le_iff₀' p.pos).mp e.le
  let W : Series S (S.Z N) (b h) K := ⟨D.part,D.sub,D.full,fun _ _ lt => grow _ _ lt⟩
  exact t h q S sm w.foot N δ z a tiny W

end
end Voronoi.AxisTests
