import Voronoi.LocalTravel.Next

/-!
# Advance propagates along any short walk
-/

namespace Voronoi.LocalTravel

open Finset Exponent Exponent.Count Nearest Travel Synchrony OffsetOrder OffsetWalks LocalPlanes
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {F : S.label → S.label → Prop} {U V N X : R3} {b n m k l h J q : ℕ}
variable {i j : Fin n} {a a' : Bool} {E : Finset (S.label × S.label)}
variable {e f g : S.label × S.label} {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ} {w : Fin b → Fin n}

theorem along (p : SetUp S σ F R D) (t : Test S V)
    (u : 0 < i.val) (v : i.val + 2*(l+1) ≤ j.val)
    (s : OffsetWalks.Steps (edges F) e l f)
    (y : F e.1 e.2) (z : F f.1 f.2) (a : Bool) :
    Travel.read V (σ a) (spot S R i ⟨e,y⟩ a) + 10000*D i ⟨e,y⟩ ≤
      Travel.read V (σ a) (spot S R j ⟨f,z⟩ a) := by
  induction s generalizing j with
  | start =>
    exact adjacent p t u (by omega) (.inl rfl) a
  | @next l f g s h _ ih =>
    let k : Fin n := ⟨i.val + 2*(l+1),by omega⟩
    have low : 0 < k.val := by dsimp [k]; omega
    have high : k.val+2 ≤ j.val := by dsimp [k]; omega
    let x : Edges F := ⟨f,mem_edges.mp s.last⟩
    exact (ih (j:=k) le_rfl x.property).trans
      ((le_add_of_nonneg_right (show 0 ≤ 10000*D k x from
        mul_nonneg (by norm_num) (p.pos _ _).le)).trans
        (adjacent p t low high (e:=x) (f:=⟨g,z⟩) h a))

theorem ahead (p : SetUp S σ F R D) (t : Test S V)
    (u : 0 < i.val) (v : i.val + 2*(l+1) ≤ j.val)
    (s : OffsetWalks.Steps (edges F) e l f)
    (y : F e.1 e.2) (z : F f.1 f.2) (a a' : Bool) :
    Travel.read V (σ a) (spot S R i ⟨e,y⟩ a') + 9000*D i ⟨e,y⟩ ≤
      Travel.read V (σ a) (spot S R j ⟨f,z⟩ a) := by
  linarith only [along p t u v s y z a,any_start p t ⟨e,y⟩ i a a',p.pos i ⟨e,y⟩]

end
end Voronoi.LocalTravel
