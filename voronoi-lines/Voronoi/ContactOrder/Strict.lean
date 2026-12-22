import Voronoi.ContactOrder.Separation

/-!
# Applying support comparisons without assuming distinct copies
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}

namespace Barrier
variable {i j : G.edge}

theorem left (u : Mixed.Win G.A G.B (G.l i) (G.m i) X) (j : G.edge) :
    (G.A (G.l j)).score X ≤ (G.A (G.l i)).score X := by
  rcases eq_or_ne (G.l i) (G.l j) with p|p
  · rw [p]
  exact (u.left _ p).le

theorem right (u : Mixed.Win G.A G.B (G.l i) (G.m i) X) (j : G.edge) :
    (G.B (G.m j)).score X ≤ (G.B (G.m i)).score X := by
  rcases eq_or_ne (G.m i) (G.m j) with p|p
  · rw [p]
  exact (u.right _ p).le

theorem offset {U V : Site R3} (a : V.score X ≤ U.score X) (b : U.score Y ≤ V.score Y)
    (O : R3) : inner ℝ (Y-X) ((U.foot X-O)-(V.foot Y-O)) ≤ 0 := by
  rw [sub_sub_sub_cancel_right]
  exact Height.pressure a b

theorem conflict {D F x : ℝ} (p : 0 < d) (m : 1000*d ≤ D) (h : 1000*d ≤ F)
    (l : Mixed.Win G.A G.B (G.l i) (G.m i) X)
    (r : Mixed.Win G.A G.B (G.l j) (G.m j) Y)
    (across : Height.h g.N (Y-X) = x • g.e)
    (a : ‖(G.A (G.l j)).foot Y-O‖ ≤ d/100)
    (alt : |Height.z g.N ((G.A (G.l j)).foot Y-O)| ≤ d^2/100)
    (b : FarFoot g.N g.e ((G.B (G.m i)).foot X-O) d)
    (u : FarFoot g.N (-g.e) ((G.A (G.l i)).foot X-O) D)
    (v : FarFoot g.N g.e ((G.B (G.m j)).foot Y-O) F) : False := by
  have eq := equal p m h a alt b u v across
    (offset ((left l j).trans_eq l.tie) ((right r i).trans_eq r.tie.symm) O)
    (offset (left l j) (left r i) O) (offset (right l j) (right r i) O)
  subst Y
  have k : G.l i = G.l j := by
    by_contra n
    exact (l.left _ n).not_ge (r.left _ (Ne.symm n)).le
  rw [← k] at a
  have s := abs_real_inner_le_norm (-g.e) ((G.A (G.l i)).foot X-O)
  rw [norm_neg,g.norme,one_mul] at s
  linarith only [a,(abs_le.mp s).2,u.front,m,p]

end Barrier

end
end Voronoi.ContactOrder
