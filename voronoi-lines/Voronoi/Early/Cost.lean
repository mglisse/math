import Voronoi.Early.Motion

/-!
# The number of outer blocks depends only on the motion test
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

def length (V : Motion χ) (D q : ℕ) :=
  Anchors.amount 0 D (V.need+1) * Strips.steps D q

def cost (V : Motion χ) (g : ℕ → ℕ) (h : ℕ) :=
  density (V.price V.need h)+g h*(2*V.need)

theorem slow (V : Motion χ) {g : ℕ → ℕ} (u : Slow g) : Slow (cost V g) :=
  (V.slow _).density.add (u.mul (Slow.const _))

theorem price (V : Motion χ) (o : Branches.Traversal w) (u : Ordered w r)
    (pr : 1 ≤ R) (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (sz : length V D q ≤ n)
    {g : ℕ → ℕ} (test : Test S U l good R q (g (levels S.n))) :
    Price id (fun x _ => x) F (cost V g (levels S.n)) := by
  by_cases a : ∃ x y, F x y
  case neg => exact Price.empty fun x y h => a ⟨x,y,h⟩
  obtain ⟨x,y,h⟩ := a
  letI : Nonempty (Edge F) := ⟨⟨(x,y),h⟩⟩
  have pos : 0 < Strips.steps D q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨O,d,t,v,b⟩ := bands (m:=V.need) o u pr pack pos sz
  exact split (motion V le_rfl b pr)
    (fun j => stuck o u pr pack le_rfl test O j (v j))

end
end Voronoi.Early
