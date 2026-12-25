import Voronoi.LengthRows.Last

/-!
# Removing the exceptions with large length or width
-/

namespace Voronoi.LengthRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers Lengths
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ) (p : Rising.Units P c ε η R 1)
include cfg pc p

theorem framed (tiny : ceiling 6*c ≤ 1) :
    ∃ f, Rate .height 1 f ∧ ∀ n : ℕ,
      Guard.Pays (χ:=some d) (Flight.Framed (Lengths.Rule n) c R) (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := last cfg pc p
  obtain ⟨g,b,z⟩ := ShortRows.samples (some d) (by norm_num [threshold] : (1:ℝ) ≤ threshold)
  obtain ⟨u,d₁,v⟩ := PowerRows.triples (some d)
  have t := (Rate.const 16).mul d₁
  refine ⟨_,(Rate.const 4).mul (b.add (t.add s)),?_⟩
  intro n S h
  have w : Guard.Pays (χ:=some d) (Reduced (2*sufficient n+100)) (fun l => Lengths.fee n*(16*u l)) := by
    intro T e
    have a₀ := v T (Tilted.fee (sufficient n)) ⟨_,rfl,e⟩
    refine a₀.trans (Nat.mul_le_mul_left _ ?_)
    dsimp only
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Lengths.first _)
  have a₀ : Guard.Pays (χ:=some d) (Soft.Eligible threshold) (fun l => Lengths.fee n*g l) :=
    fun T e => (z T e).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Lengths.fee_pos n)))
  have v₀ : Guard.Pays (χ:=some d) (Flight.Framed (Lengths.Rule n) c R)
      (fun l => 4*(Lengths.fee n*g l+(Lengths.fee n*(16*u l)+Lengths.fee n*f l))) :=
    (a₀.either (w.either (y n))).layers (fun _ => 4) (fun _ h => Lengths.partition h p.narrow tiny)
  exact (v₀ S h).trans_eq (by ring)

end
end Voronoi.LengthRows
