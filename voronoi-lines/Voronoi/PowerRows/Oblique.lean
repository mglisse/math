import Voronoi.PowerRows.Last

/-!
# Trading a width comparison for a condition on the angle
-/

namespace Voronoi.PowerRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

open Tilted

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ) (p : Rising.Units P c ε η R 1)
include cfg pc p

theorem oblique :
    ∃ f, Rate .height 1 f ∧ ∀ n : ℕ, 1 ≤ n →
      Guard.Pays (χ:=some d) (Flight.Framed (Tilted.Rule n) c R) (fun l => Tilted.fee n*f l) := by
  obtain ⟨f,s,y⟩ := last cfg pc p
  obtain ⟨g,b,z⟩ := ShortRows.samples (some d) (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨u,d₁,v⟩ := triples (some d)
  refine ⟨_,(Tier.Rate.const 4).mul (b.add (d₁.add s)),?_⟩
  intro n k S h
  have w : Guard.Pays (χ:=some d) (Reduced (2*n+100)) (fun l => Tilted.fee n*u l) :=
    fun T e => v T (Tilted.fee n) ⟨2*n+100,rfl,e⟩
  have a₀ : Guard.Pays (χ:=some d) (Soft.Eligible 4) (fun l => Tilted.fee n*g l) :=
    fun T e => (z T e).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (fee_pos n)))
  have bound : Guard.Pays (χ:=some d) (Flight.Framed (Tilted.Rule n) c R)
      (fun l => 4*(Tilted.fee n*g l+(Tilted.fee n*u l+Tilted.fee n*f l))) :=
    (a₀.either (w.either (y n k))).layers (fun _ => 4) (fun _ => Tilted.partition)
  exact (bound S h).trans_eq (by ring)

end
end Voronoi.PowerRows
