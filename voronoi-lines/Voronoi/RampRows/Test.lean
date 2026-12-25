import Voronoi.RampRows.Bound

/-!
# A uniform local test for both coarse lists
-/

namespace Voronoi.RampRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression NodeRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label} {B : BranchRows.Selection n b k}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}

def Coarse (p : Plot.Parameters (some d)) (F h N : ℕ) :=
  ∃ b D, RunLists.Cost F h b D N ∧
    ∀ {S : Sample R3 (some d)} {f : Model S p} (s : Scene f) {w : s.Cell → ℕ},
      Branches.Traversal w → ∀ e, PairLists.Repeated S.M s.coarse s.leaf (f.R.long e) w h b D

theorem coarse (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) (F : ℕ) :
    Needle.Uniform (Coarse p F) (Rate .height 1) := by
  obtain ⟨K,pos,f⟩ := TopRows.price d (le_refl (1:ℝ)) (by linarith only [cfg.big] : 1 ≤ H)
  obtain ⟨k,g⟩ := pow_unbounded_of_one_lt (4*K) (by norm_num : (1:ℝ) < 16)
  obtain ⟨x,y,u,v,test⟩ := f 1 (TopPins.slots b) (TopPins.cost b J 1)
    (by unfold TopPins.slots; omega)
  have a : Rate .height 0 (fun h => BranchRows.span (x h+1) k) :=
    ((u.add (.const 1)).mul (.const _)).add (.const 1)
  refine ⟨_,RunLists.price a v F,?_⟩
  intro h N low
  refine ⟨BranchRows.span (x h+1) k,y h,⟨BranchRows.big (Nat.succ_pos _),low⟩,?_⟩
  intro S f s w ord e
  obtain ⟨B,r⟩ := Powers.prepare p.units f.group (Tilted.plan f.data.routes)
  exact repeated ord pos g.le (test (TopPins.count cfg pc r 1)) e

end
end Voronoi.RampRows
