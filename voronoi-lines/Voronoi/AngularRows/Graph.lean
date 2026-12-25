import Voronoi.AngularRows.Layers
import Voronoi.Exponent.AngularDecomposition

/-!
# Local angular test across arbitrarily many radius bands
-/

namespace Voronoi.AngularRows

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression CoreTable
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {U B : R3} {D : ℝ} {Y : Exposure.Layout S} {k : ℕ}

open LocalTilt (slots fee net)
open NearAxes (Fine)

/-- The origin for the shifted bisector can be chosen independently
of the angular reference. -/
theorem pivot :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∃ G : ℝ, 1 ≤ G ∧
      ∀ d : ℕ, ∃ b J : ℕ, 0 < b ∧
      ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
        {n L : ℕ} {K : ℝ} {T : Table S Z n}, b ≤ n → G ≤ K →
          Pivot T V E L K c → ThinAt V E (J*L) := by
  obtain ⟨decomp⟩ := RealAlgebra.Context.angular 1
  obtain ⟨p,sc⟩ := AngularScale.scales decomp
  refine ⟨p.δ/1000,div_pos p.pos (by norm_num),?_⟩
  intro c pc cap
  have g : Fine p c := ⟨pc,by linarith only [cap]⟩
  obtain ⟨k,⟨N⟩⟩ := net pc
  refine ⟨64*p.G,by linarith only [p.large],fun d =>
    ⟨2*slots p d k,fee p d k,by unfold slots; positivity,?_⟩⟩
  intro S Z β E V n L K T many wide q
  exact graph_of N q g wide sc many

/-- In a box of contacts, if every change of normal resolves the box on
the scale of its own radius, a constant number of angular observations
suffices. Only incident edges need comparable starting normals and
ordered angular scales. -/
theorem graph :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∃ G : ℝ, 1 ≤ G ∧
      ∀ d : ℕ, ∃ b J : ℕ, 0 < b ∧
      ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
        {n L : ℕ} {K D : ℝ} {T : Table S Z n}, b ≤ n → G ≤ K →
          Field T V E L K D c → ThinAt V E (J*L) := by
  obtain ⟨c₀,v,f⟩ := pivot
  refine ⟨c₀,v,?_⟩
  intro c pc cap
  obtain ⟨G,g,r⟩ := f c pc cap
  refine ⟨G,g,?_⟩
  intro d
  obtain ⟨b,J,m,t⟩ := r d
  refine ⟨b,J,m,?_⟩
  intro S Z β E V n L K D T many wide q
  exact t many wide (q.pivot (m.trans_le many))

end
end Voronoi.AngularRows
