import Voronoi.Early.Blocks

/-!
# One moving-pair test for all edges escaping every block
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

variable {t : Fin m → Fin k → Fin n} {d : Annuli m (ratio 32 R)}

theorem motion (V : Motion χ) (n₀ : V.need ≤ m)
    (bands : Bands r O d t) (p : 1 ≤ R) :
    Price id (fun x _ => x) (Free r O t) (density (V.price m (levels S.n))) := by
  obtain ⟨a,u,v⟩ := select bands p
  apply u.move V n₀ (OrderEmbedding.ofStrictMono id strictMono_id) (fun _ _ g => g)
  intro x y g j
  change ∀ z, z = x ∨ z = y → ¬TwoScales.Small S O (l (marks a j x y) x y) (marks a j x y) z
  rw [read a j g]
  intro z e b
  exact v j ⟨(x,y),g⟩ ⟨z,e,b⟩

end
end Voronoi.Early
