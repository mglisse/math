import Voronoi.TransverseRows.Loans

/-!
# Reducing a prepared sample to the anchor test
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

theorem fixed (D₀ : DiameterRows.Scheme d) (scale : TransverseCap.Scale C η)
    (g : TransverseCap.Modulus A C) (high : 10^8 ≤ J)
    (assign : ∀ S : Sample R3 (some d), ∃ w, ∃ tag : Breadth.Keys S q,
      Breadth.Loans S η (10*C) w tag) (pg : 1 ≤ G) (pb : 0 < b) (cost : ℕ → ℕ)
    (z : ∀ {S : Sample R3 (some d)} {w : Finset S.label → ℝ} {tag : Breadth.Keys S q},
      PinnedScale.Law S w tag η (PinnedScale.factor C) → (∀ i ∈ S.M, H*S.d i ≤ S.r i) →
        ∀ L, AnchorRows.Bound S w G L b (cost L)) :
    Guard.Bound (χ:=some d) (fun S => Nearby.Turning A S ∧ Prepared D₀ H J S)
      (Rate .height 1) := by
  obtain ⟨K,pk,test⟩ := EscapeRows.estimate d pg
  obtain ⟨L,price⟩ := EqualBoxes.price D₀ scale.pos scale.cap pk
  obtain ⟨x,y,u,v,ready⟩ := test L b (cost L) pb
  obtain ⟨f,r,pay⟩ := price u v
  refine ⟨f,r,?_⟩
  rintro S ⟨t,p⟩
  obtain ⟨w,tag,h⟩ := assign S
  obtain ⟨safe,large,law⟩ := conditions p t scale g high h
  exact pay S w p.toTall safe large (ready (z law p.tall L) _)

end
end Voronoi.TransverseRows
