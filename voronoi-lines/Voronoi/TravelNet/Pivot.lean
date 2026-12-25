import Voronoi.TravelNet.Points

/-!
# One representative for each pair
-/

namespace Voronoi.TravelNet

open Finset Exponent Exponent.Count Grouping Synchrony
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {F : α → α → Prop} {x : α}
variable {P : Edges F → R3} {w : Edges F → ℝ} {e f k : Edges F}
variable {B q n : ℕ} {S : Finset (Edges F)} {g : Edges F → Edges F}

structure Same {α : Type} {F : α → α → Prop} (P : Edges F → R3) (w : Edges F → ℝ)
    (k e : Edges F) : Prop where
  close : dist (P e) (P k) ≤ w e
  lo : w k ≤ w e
  hi : w e ≤ 2*w k

theorem pivot (p : Data P w) (t : Net univ S (key P w) w w g) (e : Edges F) : Same P w (g e) e := by
  have v := t.close e (mem_univ _)
  rw [key,key,Prod.dist_eq,Real.dist_eq,max_le_iff] at v
  have h := t.minimal e (mem_univ _)
  exact ⟨by linarith only [v.1,h,p.pos e],h,by linarith only [(abs_le.mp v.2).2,p.pos (g e)]⟩

omit [Fintype α] in
theorem Data.dist (p : Data P w) (y : touches x e) (z : touches x f) :
    dist (key P w e) (key P w f) ≤ 200*w f := by
  rw [key,key,Prod.dist_eq,Real.dist_eq,max_le_iff]
  exact ⟨p.near y z,abs_le.mpr (by constructor <;> linarith only [p.small y z,p.pos e,p.pos f])⟩

end
end Voronoi.TravelNet
