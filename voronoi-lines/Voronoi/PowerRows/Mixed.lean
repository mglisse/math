import Voronoi.PowerBand.Uniform
import Voronoi.Powers.Reduced
import Voronoi.ShortRows.Combine

/-!
# One choice per pair and a test for wide chords
-/

namespace Voronoi.PowerRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

theorem blend (χ : Option ℕ) :
    ∃ f, Rate .height 1 f ∧ ∀ m, Guard.Pays (χ:=χ) (Mixed m) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := PowerBand.uniform χ
  refine ⟨_,(Rate.const (2^(4*4))).mul s,?_⟩
  intro m S h
  have v : Guard.Pays (χ:=χ) (Law m) (fun l => (m+1)*f l) :=
    fun T t => y T _ ⟨m,rfl,t⟩
  exact (v.layers (fun _ => 2^(4*4)) (fun _ => parts) S h).trans_eq (by ring)

theorem mixed (χ : Option ℕ) :
    ∃ f, Rate .height 1 f ∧ ∀ m,
      Guard.Pays (χ:=χ) (fun S => Mixed m S ∨ Soft.Eligible 4 S) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := blend χ
  obtain ⟨g,t,z⟩ := ShortRows.samples χ (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨_,s.add t,?_⟩
  intro m S h
  have alt : Guard.Pays (χ:=χ) (Soft.Eligible 4) (fun l => (m+1)*g l) :=
    fun T a => (z T a).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))
  exact ((y m).either alt S h).trans_eq (by ring)

end
end Voronoi.PowerRows
