import Voronoi.Registry.Length

/-!
# Point lists at the actual sample height
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

open Spots

theorem lists (χ : Option ℕ) (p : 0 < ε) :
    ∃ u, Tier.Rate .height 2 u ∧ ∀ S : Sample R3 χ, (∀ i ∈ S.M, i.card = 3) →
      ∃ H : Finset ((S.label × S.label) × R3),
        H.card ≤ (support S.M).card * u (levels S.n) ∧ Good S S.M (points S) ε H := by
  obtain ⟨M,a⟩ := Current.motion_for .height χ
  obtain ⟨b,t⟩ := pow_unbounded_of_one_lt (512/ε) (by norm_num : (1:ℝ) < 16)
  let k := b+1
  have g : 512 ≤ 16^k * ε := ((div_lt_iff₀ p).mp t).le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) p.le)
  obtain ⟨B,h⟩ := Spatial.packing R3 8
  obtain ⟨D,s⟩ := Spatial.packing R3 (2*16^k+2)
  obtain ⟨F,u⟩ := Spatial.packing R3 (200*(4*16^k)+2)
  have e := expense a F
  refine ⟨_,(Rate.const (Fintype.card (Palette B k D))).mul (charge e),?_⟩
  exact fun S three => collected (M:=M (levels S.n)) S h (Nat.succ_pos b) s u g three
    (Depot.allowed (plenty ..) le_rfl)

end
end Voronoi.Registry
