import Voronoi.Soft.Rays

/-!
# Orientation does not affect the short pair hypotheses
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

open Bundle

theorem Patch.face (b : Patch S D₀ a K η B) (N : R3) :
    Patch (orient S N) D₀ a K η B := by
  refine ⟨?_,fun _ _ _ e => b.one ⟨e.mem,e.left,e.right,e.ne⟩,?_,b.mate,?_,?_⟩
  · intro i m
    obtain ⟨Z,d,p⟩ := b.anchor i m
    refine ⟨Z,d,p.pos,p.small,?_,?_⟩
    · intro x l
      rw [orient_Q]
      exact p.all _ l
    intro x y e l r
    rw [Clusters.len_face,orient_Q]
    exact p.span ⟨e.mem,e.left,e.right,e.ne⟩ l r
  · intro i x y e
    rw [Clusters.len_face]
    exact b.sep ⟨e.mem,e.left,e.right,e.ne⟩
  · intro i x y e
    rw [Clusters.len_face]
    exact b.tiny ⟨e.mem,e.left,e.right,e.ne⟩
  intro i x y e
  have eq : gap (orient S N) x y = gap S x y := Flight.gap_face (S.L x) (S.L y) N
  unfold Steady Room
  simp only [eq,size,Clusters.side_face,Clusters.len_face]
  exact b.pair ⟨e.mem,e.left,e.right,e.ne⟩

end
end Voronoi.Soft
