import Voronoi.Chords.Ascent

/-!
# The graph costs of the two regular cases
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

/-- All packing numbers are fixed before the sample is chosen. -/
structure Regular (P : Angles χ) (c B K R : ℝ) where
  small : c ≤ 1/4
  down : request (c/400) (P.atQ 0).K ≤ R
  up : Rise (c/2) (P.atQ 0).δ (P.atQ 0).K R
  endsN : ℕ
  endsPack : Spatial.Packing (R3 × R3) (20000/c+1) endsN
  slopeN : ℕ
  slopePack : Spatial.Packing ℝ (Real.log (slopeFactor c K) / Real.log 2 + 1) slopeN
  widthN : ℕ
  widthPack : Spatial.Packing ℝ (Real.log (widthFactor c B K) / Real.log 2 + 1) widthN
  axisN : ℕ
  color : R3 → Fin axisN
  near : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → color X = color Y → ‖X-Y‖ < c^2/100000000

def part (h : q ≤ n) : Fin q → Fin n := Fin.castLE h

theorem mono_part (h : q ≤ n) : StrictMono (part h) := fun _ _ g => g

variable {W₀ : Table S n}

theorem Below.take (h : Below S F W₀ c) (e : ∀ ⦃x y⦄, G x y → F x y) (r : Fin q → Fin n) :
    Below S G (pass W₀ r) c := fun _ _ _ _ f g t => h (e f) (e g) (r t)

theorem Above.take (h : Above S F W₀ c) (e : ∀ ⦃x y⦄, G x y → F x y) (r : Fin q → Fin n) :
    Above S G (pass W₀ r) c := fun _ _ _ _ f g t => h (e f) (e g) (r t)

namespace Regular
variable (a : Regular P c B K R)

def commonCost (h : ℕ) := density (P.labels h)*(2*(a.endsN*2))
def belowCost (h : ℕ) := a.commonCost h*(2*(a.slopeN*2))
def aboveCost (h : ℕ) := a.commonCost h*(2*(a.widthN*2))*(2*a.axisN)
def cost (h : ℕ) := a.belowCost h + a.aboveCost h

theorem slow : Slow a.cost :=
  let p := P.slow.density.mul (Slow.const (2*(a.endsN*2)))
  (p.mul (Slow.const _)).add ((p.mul (Slow.const _)).mul (Slow.const _))

theorem below (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (lo : Below S F W₀ c)
    (s : ShortLegs S c F W₀ (lowCap S W₀ B))
    (l : 4 ≤ n) (r : (P.atQ 0).b+2 ≤ n) (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name K (slope S)) :
    Price π₀ name F (a.cost (levels S.n)) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have b := p.slope_comp lo s (show i < j from Nat.zero_lt_one) left lock
  refine Price.grow ?_ (Nat.le_add_right (a.belowCost (levels S.n)) _)
  refine bands (slopeFactor_pos p.bound.pc K) a.slopePack (fun _ _ g => (p.mixed g i).ps) b ?_
  intro G sub u v f sl
  exact below_band P (p.take sub (mono_part r)) (lo.take sub (part r))
    a.down left a.endsPack f sl

theorem above (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (hi : Above S F W₀ c)
    (s : ShortLegs S c F W₀ (highCap S B))
    (l : 4 ≤ n) (r : (P.atQ 0).b+2 ≤ n) (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name K (volume S)) :
    Price π₀ name F (a.cost (levels S.n)) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l₀ : Fin n := ⟨3,by omega⟩
  let W := fun z x y => F x y ∧ a.color (axis S x y) = z
  refine Price.grow ?_ (Nat.le_add_left (a.aboveCost (levels S.n)) _)
  refine Price.finite W (Fintype.card_fin _).le (fun _ _ h => ⟨_,h,rfl⟩) ?_
  intro z
  have sub : ∀ ⦃x y⦄, W z x y → F x y := fun _ _ h => h.1
  have near : Together (S:=S) (W z) (axis S) (c^2/100000000) := by
    intro x y u v e f
    rw [dist_eq_norm]
    exact (a.near _ _ (p.mixed e.1 i).axis_unit.le (p.mixed f.1 i).axis_unit.le
      (e.2.trans f.2.symm)).le
  have b := (p.sub sub).width_comp (hi.take sub id) (fun _ _ g => s g.1)
    (show i < j from Nat.lt_succ_self 0) (show j < k from Nat.lt_succ_self 1)
    (show k < l₀ from Nat.lt_succ_self 2) near left lock
  refine bands (widthFactor_pos c B K) a.widthPack (fun _ _ g => (p.mixed g.1 i).pw) b ?_
  intro G e u v f sl
  have m : ∀ ⦃x y⦄, G x y → F x y := fun _ _ g => (e g).1
  exact above_band P (p.take m (mono_part r)) (hi.take m (part r))
    a.small a.up left a.endsPack f sl

end Regular

end
end Voronoi.Chords
