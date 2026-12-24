import Voronoi.Once.Route
import Voronoi.Once.Partitions
import Voronoi.Shadow.Features
import Voronoi.Soft.Count
import Voronoi.Lengths.Count
import Voronoi.Tilted.Count

/-!
# Why it suffices to count colored triples with optional tests
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

def Three (S : Sample R3 χ) := ∀ i ∈ S.M, i.card = 3

theorem Three.stable : Flight.Stable (χ:=χ) Three := by
  constructor
  · intro S h I j i m
    exact h i (j m)
  intro S h N
  exact h

theorem skew_of_price {f : ℕ → ℕ} {d : ℕ} (v : Guard.Pays (χ:=none) Three f)
    (bound : ∀ h, h ≤ levels n → 256*f h ≤ d) : Shadow.SkewCost n d := by
  intro ι _ _ l m L r M u
  obtain ⟨U,h,t,⟨s⟩⟩ := u.retain r (by decide)
  let S : Sample R3 := ⟨ι,l,L,r,1,le_rfl,by decide,U,s⟩
  have b : U.card ≤ (support U).card * f (levels S.n) :=
    v S (fun _ x => s.size _ x)
  have size : levels S.n ≤ levels n :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left m _))
  have small := bound _ size
  exact (t.trans (Nat.mul_le_mul_left 256 b)).trans
    ((le_of_eq (by ring : 256*((support U).card*f (levels S.n)) =
      256*f (levels S.n)*(support U).card)).trans
        (Nat.mul_le_mul small (card_le_card (support_mono h))))

theorem skew (g : Guard.Bound (χ:=none) Three) : Shadow.SkewEstimate := by
  obtain ⟨f,y,v⟩ := g
  obtain ⟨k,c⟩ := ((Repetition.Small.const 256).mul y).bound
  exact ⟨k,fun _ _ => skew_of_price (f:=f) v fun h size =>
    (c h).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right size) _) _)⟩

/-- This selection may depend on the whole finite configuration.
The cost and the reciprocal fraction kept are uniform in the number
of labels. -/
def Selected (depth₀ : ℕ) (Q : Sample R3 χ → Prop) :=
  ∃ N L : ℕ → ℕ, Agreement.Bound depth₀ N ∧ Agreement.Bound depth₀ L ∧ ∀ S, Q S →
    Sight.Select S.M (L (levels S.n)) (Double.Class (levels S.n) (N (levels S.n)))

theorem Selected.bound {depth₀ : ℕ} {Q : Sample R3 χ → Prop} (v : Selected depth₀ Q) :
    Guard.Bound (χ:=χ) Q (Once.Cost depth₀) := by
  obtain ⟨N,L,s,t,f⟩ := v
  exact ⟨_,((Once.rate s).scale 6).mul t,
    fun S b => Double.selected (f S b)⟩

end
end Voronoi.Needle
