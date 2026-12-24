import Voronoi.SoftTests.Rows

/-!
# Two length scales with the partner information fixed
-/

namespace Voronoi.SoftTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Copies ShortPairs Soft
variable {r κ : ℝ}

theorem encoded (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels)
    (d : Chords.Parameters P c B A J r) (pc : 1 ≤ C)
    (pe : 0 < η) (le : η ≤ c^2/10000) :
    Guard.Bound (χ:=χ) (fun S => Built P c B η C K S ∧ TwoScales.Encoded S J) (Rate μ 2) := by
  let R := max 1 (max r (max K (20200/η)))
  have pr : 1 ≤ R := le_max_left _ _
  have rr : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have ss : max K (20200/η) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have step : 20100 < η*R := by
    rw [mul_comm]
    exact lt_of_lt_of_le (by norm_num : (20100:ℝ) < 20200)
      ((div_le_iff₀ pe).mp ((le_max_right _ _).trans ss))
  have m := rows pv d
  obtain ⟨n₀,pack⟩ := Spatial.packing (R3 × ℝ) (64*TwoScales.ratio C R+2)
  obtain ⟨k₀,tree⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨v,p,t⟩ := Receipts.radius (μ:=μ) (χ:=χ)
  have s := Receipts.total pv pz d m
  refine ⟨_,Receipts.toll (k₀*2) (Receipts.length pv m n₀)
    (s.lift (by cases μ <;> decide)) ((Rate.const 113).mul p),?_⟩
  rintro S ⟨⟨F,z⟩,β,u,w,π₀,name,marks,h,left,lock,vol⟩
  let V := V (levels S.n)
  exact TwoScales.placed V (m:=length d V) (g:=Soft.price V (d.cost V)) pc pr pack tree z.placed (t S) h
    (z.bottom ((le_max_left _ _).trans ss) (Nat.le_add_right _ _))
    (long_test V d z.limits rr pe le step left lock vol z.long pr (Nat.le_add_left _ _))

end
end Voronoi.SoftTests
