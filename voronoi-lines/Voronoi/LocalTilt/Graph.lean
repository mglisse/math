import Voronoi.LocalTilt.Groups
import Voronoi.Exponent.AngularDecomposition

/-!
# The small-foot bound in a single radius band
-/

namespace Voronoi.LocalTilt

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable StarTriples Compression ShiftAngles NearAxes
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {M D k : ℕ} {Y : Exposure.Layout S} {B : R3}
variable {N : Net k c} {a₀ : Code k}

/-- No parameter defining the local scale gap depends on d or on
the sample. The number and price of the layers may depend on d. -/
theorem graph :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∃ G : ℝ, 1 ≤ G ∧
      ∀ d : ℕ, ∃ b J : ℕ, 0 < b ∧
      ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
        {n L : ℕ} {K : ℝ} {T : Table S Z n}, b ≤ n → G ≤ K →
          Valid T V E L K → SmallFeet T E c → ThinAt V E (J*L) := by
  obtain ⟨decomp⟩ := RealAlgebra.Context.angular 1
  obtain ⟨p,sc⟩ := AngularScale.scales decomp
  refine ⟨p.δ/1000,div_pos p.pos (by norm_num),?_⟩
  intro c pc cap
  have g : Fine p c := ⟨pc,by linarith only [cap]⟩
  obtain ⟨k,⟨N⟩⟩ := net pc
  let G := max (64*p.G) (1/c)
  have w : 64*p.G ≤ G := le_max_left _ _
  have u : 1/c ≤ G := le_max_right _ _
  have l : 1 ≤ G := by linarith only [w,p.large]
  refine ⟨G,l,fun d => ⟨2*slots p d k,fee p d k,by unfold slots; positivity,?_⟩⟩
  intro S Z β E V n L K T many high q h
  have a : 1 ≤ c*K := by rw [mul_comm]; exact (div_le_iff₀ pc).mp (u.trans high)
  exact graph_of N q h g (w.trans high) a sc many

end
end Voronoi.LocalTilt
