import Voronoi.TravelBoxes.Combine
import Voronoi.LocalMount.Fees

/-!
# A single exponential per supporting pair for a common travel scale
-/

namespace Voronoi.TravelBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)}

variable (A : NormalRows.Scheme d M c K)

theorem poly (m k : ℕ) : Rate .height 0 (length A m k) :=
  (NormalRows.poly A).add (BoxKeys.poly d m k)

theorem single (m k L : ℕ) : Rate .height 1 (cost A m k L) :=
  (NormalRows.single A L).add (BoxKeys.single d m k L)

include A in
theorem price : Guard.Bound (χ:=some d)
    (fun S => ∃ U D H, Scope S U D H M c) (Rate .height 1) := by
  obtain ⟨L,u⟩ := LocalMount.price d (R3 × R3)
  obtain ⟨k,⟨N⟩⟩ := Synchrony.net
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  obtain ⟨f,r,pay⟩ := u A.sizes.one (poly A m k) (single A m k L)
  refine ⟨f,r,?_⟩
  rintro S ⟨U,D,H,v⟩
  exact pay S (combine A v N paths _ _)

theorem bound (d : ℕ) (W : ℝ) :
    ∃ M c : ℝ, W ≤ M ∧ 10000 ≤ M ∧ 0 < c ∧ Guard.Bound (χ:=some d)
      (fun S => ∃ U D H, Scope S U D H M c) (Rate .height 1) := by
  obtain ⟨M,c,K,l,⟨A⟩⟩ := NormalRows.build d W
  exact ⟨M,c,l,A.sizes.large,A.sizes.pos,price A⟩

end
end Voronoi.TravelBoxes
