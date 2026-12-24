import Voronoi.Propagation.Bound
import Voronoi.Canopy.Choose

/-!
# Using the original cells for links through rows and keys
-/

namespace Voronoi.Propagation

open Finset SpatialTree Exponent Canopy Watch Relation
open scoped Classical
noncomputable section

variable {ι : Type} {i j k : ι} {g : Net R3} {p q : ι → R3} {u v : Site R3}
variable {s e d : ι → ℝ} {a b B T ε : ℝ} {r : ι → ι → Prop}

variable {c : ι → ℤ}

def Covers (g : Net R3) (p q : ι → R3) (i : ι) (k : ℤ) (b : ℝ) :=
  g.Within k ∧ Ticks.pow16 k ≤ b ∧ dist (p i) (q i) ≤ 100*b

theorem row (x : Covers g p q i (c i) b) (y : Covers g p q j (c j) b)
    (e : g.cell (p i) (c i) = g.cell (p j) (c j)) : Link g p q i j b := by
  refine ⟨x.2.2,y.2.2,_,(g.level x.1 _).le.trans x.2.1,g.contains (p i) (c i),?_⟩
  rw [e]
  exact g.contains ..

variable {I : Finset ι} {lo hi : ι → ℤ} {z : ι → R3}

theorem key (data : Regions I g p z lo c hi) {P : R3} (m : P ∈ g.S)
    (mi : i ∈ I) (mj : j ∈ I)
    (x : Covers g p q i (c i) b) (y : Covers g p q j (c j) a)
    (h : dist P (p i) ≤ Ticks.pow16 (c i)/8)
    (l : dist P (p j) ≤ Ticks.pow16 (c j)/8) :
    Link g p q i j (max b a) := by
  refine Link.of_nodes (z:=P) (x.2.2.trans (by gcongr; exact le_max_left ..))
    (y.2.2.trans (by gcongr; exact le_max_right ..)) (g.contains (p i) (c i))
    (g.contains (p j) (c j)) ((g.level x.1 _).le.trans (x.2.1.trans (le_max_left ..)))
    ((g.level y.1 _).le.trans (y.2.1.trans (le_max_right ..))) ?_ ?_
  · rw [data.padded i mi P m h]
    exact g.contains ..
  · rw [data.padded j mj P m l]
    exact g.contains ..

end
end Voronoi.Propagation
