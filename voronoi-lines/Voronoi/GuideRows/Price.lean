import Voronoi.GuideRows.Count

/-!
# A single exponential beyond the two individual account costs
-/

namespace Voronoi.GuideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies Tier
open scoped Classical
noncomputable section

variable {d : ℕ}
variable {S : Sample R3 (some d)} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {q : ↥S.M → Node f} {o₁ o₂ : Bool} {K₀ D₀ D₁ n₀ J M : ℕ}
variable {c ε η R H G δ : ℝ} {B₀ : Stations.Data S.label}

def Pays (d : ℕ) (c ε η R : ℝ) (u₁ : ℕ → ℕ) :=
  ∀ {S : Sample R3 (some d)} {a t : Finset S.label → ℝ} {A : Finset ↥S.M}
    {n K K₀ : ℕ} {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
    {X : Finset R3} {f : SpatialTree.Levels X} {s u v q : ↥S.M → Node f}
    {U : Finset ((S.label × S.label) × Node f)} {g : Frame R3} {o o' o₁ o₂ : Bool}
    {B₀ : Stations.Data S.label},
    Column S a t A n b r x y z u g o o' → Column S a t A n b r y x z v g o₁ o₂ →
    Placed S t A s → Listed A U x y s → Listed A U x z u → Listed A U y z v →
    UnitCost A b x y z K → UnitCost A r x y z K₀ → Plot S A x y q →
    Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η R a t B₀ →
    A.card ≤ U.card*Markers.amount K K₀ (u₁ (levels S.n))

theorem price (cfg : StationRows.Setup d M J H G δ) (pc : c ≤ δ) (ε η R : ℝ) :
    ∃ f, Rate .height 1 f ∧ Pays d c ε η R f := by
  obtain ⟨R₀,k,s⟩ := TopRows.price d (by norm_num : (1:ℝ) ≤ 32)
    (by linarith only [cfg.big] : 1 ≤ H)
  obtain ⟨D₀,pk₀⟩ := Spatial.packing (R3 × ℝ) (64*(8*1+2)^4)
  obtain ⟨m,pk₁⟩ := Spatial.packing (R3 × ℝ) (64*(8*(1*(16*R₀))+2)^4)
  obtain ⟨D₁,tree⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨D,pack⟩ := Spatial.packing (R3 × ℝ) 1600
  obtain ⟨x,y,t,v,s₀⟩ := s (D₀*2) (ShortCore.span (TopPins.slots M) 0)
    (TopPins.cost M J (D₀*2)) (Nat.succ_pos _)
  have f : Rate .height 0 (fun h => TopPicks.length D₁ (x h + 1)) :=
    (t.add (.const 1)).mul (.const _)
  refine ⟨_,(FourthGrid.price f D₀ m).mul ((Rate.const 1).add
    (v.mul (.const (bill D * 2)))),?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₂ d₀ l u a b z g p ready
  exact count d₂ d₀ l u a b z g p pack k pk₀ pk₁ tree
    (s₀ (PressureJump.test cfg pc ready d₂ _))

end
end Voronoi.GuideRows
