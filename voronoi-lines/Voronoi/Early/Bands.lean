import Voronoi.Early.Inner

/-!
# One block of consecutive rows per outer annulus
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

def Bands (r : Rows S f U l good F n) (O : R3) {R : ℝ} (d : Annuli m (ratio 32 R))
    (t : Fin m → Fin k → Fin n) :=
  ∀ j s e, Seen S O (d.lo j) (d.hi j) 32
    (l (r (t j s) e).mark e.val.1 e.val.2) (r (t j s) e).mark e.val.1 e.val.2

theorem bands [Nonempty (Edge F)] (o : Branches.Traversal w) (u : Ordered w r)
    (pr : 1 ≤ R) (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (hk : 0 < k) (sz : Anchors.amount 0 D (m+1) * k ≤ n) :
    ∃ (O : R3) (d : Annuli m (ratio 32 R)) (t : Fin m → Fin k → Fin n),
      (∀ j, StrictMono (t j)) ∧ Bands r O d t := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let A (i) (p : Fin k × Edge F) := (r (Strips.index sz i p.1) p.2).base
  have a : Strips.Ordered w A := fun _ _ z x y =>
    (u _ _ (Strips.before sz z x.1 y.1) x.2 y.2).trans_le (o.mono (r _ y.2).below)
  obtain ⟨O,d,b,read⟩ := Node.rings o (a:=A) a
    (ratio_big (by norm_num) pr) pack (le_refl (Anchors.amount 0 D (m+1)))
  refine ⟨O,d,fun j => Strips.index sz (b j),fun j => Strips.across sz (b j),?_⟩
  intro j s e
  let p := r (Strips.index sz (b j) s) e
  exact ⟨p.data.hit,p.data.chord,fun z g => read j (s,e) (by norm_num) _ (p.data.near z g)⟩

end
end Voronoi.Early
