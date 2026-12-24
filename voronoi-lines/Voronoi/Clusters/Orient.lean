import Voronoi.Clusters.Rays

/-!
# Turning the directions of the lines towards a common pole
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

open Bundle (orient orient_Q)

theorem len_face (S : Sample R3 χ) (N : R3) (i : Finset S.label) (x y : S.label) :
    ShortPairs.length (orient S N) i x y = ShortPairs.length S i x y := by
  rw [ShortPairs.length,orient_Q,orient_Q]
  rfl

theorem side_face (S : Sample R3 χ) (N : R3) (i : Finset S.label) (x y : S.label) :
    side (orient S N) i x y = side S i x y := by
  change ((S.L x).face N).residual ((orient S N).Q i y) = _
  rw [orient_Q,Site.residual,((S.L x).face_same N).foot]
  rfl

theorem Patch.face (b : Patch S D₀ a K η) (N : R3) :
    Patch (orient S N) D₀ a K η := by
  refine ⟨?_,fun _ _ _ e => b.one ⟨e.mem,e.left,e.right,e.ne⟩,?_,b.mate,?_,?_⟩
  · intro i m
    obtain ⟨Z,d,p⟩ := b.anchor i m
    refine ⟨Z,d,p.pos,p.small,?_,?_⟩
    · intro x l
      rw [orient_Q]
      exact p.all _ l
    intro x y e l r
    rw [len_face,orient_Q]
    exact p.span ⟨e.mem,e.left,e.right,e.ne⟩ l r
  · intro i x y e
    rw [len_face]
    exact b.sep ⟨e.mem,e.left,e.right,e.ne⟩
  · intro i x y e
    rw [len_face]
    exact b.tiny ⟨e.mem,e.left,e.right,e.ne⟩
  intro i x y e
  rw [side_face]
  exact b.width ⟨e.mem,e.left,e.right,e.ne⟩

theorem Patch.thin (b : Patch S D₀ a K η) (pk : 1 ≤ K) (m : i ∈ S.M) : a i ≤ K*η := by
  have two : 1 < i.card := by rw [S.s.size i m]; omega
  obtain ⟨x,h,y,l,d⟩ := one_lt_card.mp two
  obtain ⟨u,n,s⟩ : ∃ u ∈ i, D₀ u := by
    rcases b.one ⟨m,h,l,d⟩ with e|e
    · exact ⟨x,h,e⟩
    exact ⟨y,l,e⟩
  obtain ⟨v,z,r,t⟩ := b.mate i m u n s
  have e : S.Hit i u v := ⟨m,n,z,r⟩
  apply le_of_mul_le_mul_right _ (S.positive_d i m)
  rw [mul_assoc K]
  exact (b.width e s t).trans
    (mul_le_mul_of_nonneg_left ((side_le _ _ _ _).trans (b.tiny e s t)) (zero_le_one.trans pk))

end
end Voronoi.Clusters
