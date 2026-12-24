import Voronoi.Early.Readings

/-!
# Counting columns in a block of close contacts
-/

namespace Voronoi.Early

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies SpatialTree TwoScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

theorem inner (o : Branches.Traversal w) (u : Ordered w r) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (sz : Strips.steps D q ≤ n)
    (test : Test S U l good R q B)
    (c : ∀ t e, (r t e).stays O) :
    Price id (fun x _ => x) F B := by
  by_cases a : ∃ x y, F x y
  case neg => exact Price.empty fun x y g => a ⟨x,y,g⟩
  obtain ⟨x,y,b⟩ := a
  letI : Nonempty (Edge F) := ⟨⟨(x,y),b⟩⟩
  have large : 1 ≤ ratio 32 R := one_le_two.trans (ratio_big (by norm_num) pr)
  obtain ⟨d,k,g⟩ := Strips.common o (ordered o u) (by norm_num : (1:ℝ) ≤ 64)
    large pack sz (O:=O) (fun t z => (r t z.1).local_cell (c t z.1) z.2)
  let a₀ : Rows S f U l good F q := fun j => r (k j)
  refine test (O:=O) (d:=d) ?_ (listed a₀)
  refine ⟨record pr ?_,?_⟩
  · intro j e
    exact (r (k j) e).seen (c _ _) (g j (e,false))
  intro x y h j
  rw [read a₀ j h]
  let e : Edge F := ⟨(x,y),h⟩
  have top : (r (k j) e).top.radius ≤ d.hi j := (g j (e,true)).2
  exact (r (k j) e).bound.trans (mul_le_mul_of_nonneg_left top (by norm_num))

end
end Voronoi.Early
