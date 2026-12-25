import Voronoi.TravelNet.Packing

/-!
# A class of edges with the same admissible origin
-/

namespace Voronoi.TravelNet

open Finset Exponent Exponent.Count Grouping Synchrony
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {F : α → α → Prop} {x : α}
variable {P : Edges F → R3} {w : Edges F → ℝ} {e f k : Edges F}
variable {B q n : ℕ} {S : Finset (Edges F)} {g : Edges F → Edges F}

def group {α : Type} {F : α → α → Prop} (P : Edges F → R3) (w : Edges F → ℝ)
    (k : Edges F) (x y : α) := ∃ e, Same P w k e ∧ e.val.1 = x ∧ e.val.2 = y

theorem cover (p : Data P w) (t : Net univ S (key P w) w w g) (x y : α) (h : F x y) :
    ∃ k ∈ around g x, k ∈ around g y ∧ group P w k x y := by
  let e : Edges F := ⟨(x,y),h⟩
  exact ⟨g e,mem (e:=e) (.inl rfl),mem (e:=e) (.inr rfl),e,pivot p t e,rfl,rfl⟩

omit [Fintype α] in
theorem comparable (a : Same P w k e) (b : Same P w k f) : w e ≤ 2*w f :=
  a.hi.trans (mul_le_mul_of_nonneg_left b.lo (by norm_num))

end
end Voronoi.TravelNet
