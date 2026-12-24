import Voronoi.AngularTest.Settings

/-!
# When one observation qualifies for one of the two graph tests
-/

namespace Voronoi.AngularTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
variable {u : Test p}

def tilt (S : Sample R3 χ) (N : R3) (i : Finset S.label) (x : S.label) :=
  dist (normal S i x) N

/-- Either both feet are close in the units given by the angle, or
we have a cylinder of the common radius H. -/
def Valid (u : Test p) (S : Sample R3 χ) (O N : R3) (H : ℝ)
    (i : Finset S.label) (x y : S.label) :=
  (∀ z, z = x ∨ z = y → u.A * dist (S.Q i z) O ≤ S.r i * tilt S N i x) ∨
    (dist (S.Q i x) O ≤ H ∧ S.r i * tilt S N i x ≤ H ∧
      u.A * H * length S i x y ≤ (S.r i * tilt S N i x)^2)

structure Reading (u : Test p) (S : Sample R3 χ) (O N : R3) (H : ℝ)
    (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  positive : 0 < tilt S N i x
  cap : tilt S N i x ≤ p.c
  valid : Valid u S O N H i x y

theorem feet (u : Test p) (v : S.Hit i x y) (l : 0 < tilt S N i x)
    (m : tilt S N i x ≤ p.c)
    (w : ∀ z, z = x ∨ z = y → u.A * dist (S.Q i z) O ≤ S.r i * tilt S N i x) (t : ‖N‖ = 1) :
    Polar.Witness (S.inUnits O one_pos) N (p.angles.atQ 0).δ i x y ∧
    tilt S N i x/10 ≤ Polar.β (S.inUnits O one_pos) N i ∧
    Polar.β (S.inUnits O one_pos) N i ≤ 4*tilt S N i x := by
  let L := S.inUnits O one_pos
  have a : L.Hit i x y := ⟨v.mem,v.left,v.right,v.ne⟩
  have e : ‖normal L i x-N‖ = tilt S N i x := by
    unfold L tilt
    rw [Guard.normal_shift,dist_eq_norm]
  have z : L.r i = S.r i := div_one _
  have g (y₀) (h : y₀ = x ∨ y₀ = y) :
      ‖L.Q i y₀‖ ≤ p.c * L.r i * ‖normal L i x-N‖ := by
    rw [z,e,Sample.shift]
    have b := dist_nonneg (x:=S.Q i y₀) (y:=O)
    linarith only [mul_le_mul_of_nonneg_right u.small b,
      mul_le_mul_of_nonneg_left (w _ h) p.units.pos.le,b]
  rw [←e]
  apply small_feet p.units.toSetup p.units.low a v.left t (e.trans_gt l) (e.le.trans m)
    (g _ (Or.inl rfl))
  intro y₀ h
  linarith only [g y₀ h,norm_nonneg (L.Q i y₀)]

end
end Voronoi.AngularTest
