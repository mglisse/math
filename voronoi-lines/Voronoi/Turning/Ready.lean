import Voronoi.Turning.Limit

/-!
# The order on representatives and the test within a group
-/

namespace Voronoi.Turning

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
open Nearby Guard
variable {D : ℕ}

theorem ready (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Guard.Bound (χ:=χ) (Ready A H K ρ) (Rate μ 2) := by
  obtain ⟨R₀,n,f,y,d,t⟩ := AxisTests.diameter p pv pz
  let R := max 1 R₀
  let T := max 400 (100*R/(ρ/100))+1
  have high : 400 < T := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have gap : 100*R < T*(ρ/100) := (div_lt_iff₀ (div_pos p.pos (by norm_num))).mp
    (lt_add_of_le_of_pos (le_max_right _ _) one_pos)
  obtain ⟨D,a⟩ := Spatial.packing (R3 × ℝ) ((2+2/(ρ/100))*512/(ρ/100))
  obtain ⟨k,s⟩ := Spatial.packing (R3 × ℝ) (64*T+2)
  obtain ⟨l,h,v⟩ := compose χ (limit_length pv y D k) (limit_cost (u:=f) pv y d)
  refine ⟨l,h,?_⟩
  rintro S ⟨w,z,ok,L,F,e,g⟩
  obtain ⟨u,j⟩ := join_sites ok p.pos p.low e g
  obtain ⟨r,m⟩ := Anchors.order F
  obtain ⟨o,q⟩ := Guard.plan j m
  apply v o
  rw [q]
  refine Guard.limit p (V (levels S.n)) w ok j m (n:=n (levels S.n))
    (f:=f (levels S.n)) ?_ (le_max_left 1 R₀) high gap (Nat.lt_succ_self _) a s
  intro q Y c D sep
  have l := le_max_right 1 R₀
  exact (t (levels S.n) q Y c (D.take le_rfl l) (sep.take _ _)).mono fun _ _ g => g.take le_rfl l

end
end Voronoi.Turning
