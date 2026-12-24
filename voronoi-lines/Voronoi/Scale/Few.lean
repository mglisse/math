import Voronoi.Scale.Either
import Voronoi.Powers.Reduced

/-!
# Reducing to a fixed number of length classes
-/

namespace Voronoi.Scale

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open Precision ShortPairs Powers

theorem few :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ (S : Sample R3 χ) p, Checked p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := either
  refine ⟨_,(Tier.Rate.const 2).mul s,?_⟩
  rintro S _ ⟨k,rfl,h⟩
  let m := Nat.log 2 (k+5)+3
  have cap : Guard.Pays (χ:=χ) (Reduced k) (fun l => 2*((m+1)*f l)) := by
    refine (y m).layers (fun _ => 2) ?_
    intro T p
    let a (i) := decide (Soft.Large T 4 i)
    refine ⟨Bool,a,(card_le_univ _).trans (by decide : Fintype.card Bool ≤ 2),?_⟩
    intro i _
    have sub : (T.piece a i).M ⊆ T.M := fun _ h => (mem_fiber.mp h).1
    by_cases b : a i = true
    · right
      intro j mj
      have l : Soft.Large T 4 j := of_decide_eq_true ((mem_fiber.mp mj).2.trans b)
      exact ⟨l,fun e => False.elim (by have := (p _ (sub mj)).1; omega)⟩
    left
    refine all_pairs (n:=k) ?_ ?_
    · intro j mj
      obtain ⟨sz,v⟩ := p j (sub mj)
      exact ⟨sz,fun x y l => v x y ⟨sub l.mem,l.left,l.right,l.ne⟩⟩
    intro j mj w
    have e : Soft.Large T 4 j := w
    exact b ((mem_fiber.mp mj).2.symm.trans (decide_eq_true e))
  exact (cap S h).trans_eq (by dsimp only [m]; ring)

end
end Voronoi.Scale
