import Voronoi.Early.Cost

/-!
# A weighted edge bound from ordered visits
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

theorem count (V : Motion χ) (o : Branches.Traversal w)
    (pr : 1 ≤ R) (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (sz : length V D q ≤ n)
    {g : ℕ → ℕ} (test : Test S U l good R q (g (levels S.n)))
    (I : Finset (S.label × S.label))
    (r : Fin n → ∀ e : I, Visit S f U l good e.val.1 e.val.2)
    (u : ∀ i j, i < j → ∀ e p, w (r i e).base < w (r j p).top) :
    Timeline.Cheap I (cost V g (levels S.n)) := by
  let a : Rows S f U l good (fun x y => (x,y) ∈ I) n := r
  exact price V o (r:=a) u pr pack sz test I (fun _ h => ⟨h,rfl,rfl⟩)

end
end Voronoi.Early
