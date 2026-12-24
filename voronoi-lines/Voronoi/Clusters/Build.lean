import Voronoi.Clusters.Segment

/-!
# Building a single tree containing all the paths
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

variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}

theorem Anchor.segment (b : Anchor S D₀ K i Z d) (k : 1 ≤ K) (m : i ∈ S.M) (hz : Z ∈ X₀)
    (lo : f.scale 0 ≤ d/2) (hi : S.d i ≤ f.scale f.top) :
    ∃ p q₀ : Node f, Segment S D₀ K i p q₀ := by
  have v := b.lo k
  have h := (div_le_self (S.positive_d i m).le (base_big k)).trans hi
  obtain ⟨t,ht,l,r⟩ := f.select lo (v.trans h)
  obtain ⟨u,hu,a,w⟩ := f.select (lo.trans v) h
  have up : t ≤ u := by
    refine f.strict.le_iff_le.mp (l.trans ?_)
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 16)
    refine le_trans ?_ w
    rw [le_div_iff₀ (one_pos.trans_le (base_big k))]
    unfold base
    linarith only [b.small,mul_pos (sq_pos_of_pos (one_pos.trans_le k)) b.pos]
  refine ⟨f.node hz hu,f.node hz ht,Node.subtree hz ht up hu,?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (one_pos.trans_le (base_big k))).mp a
  · exact fun _ _ e => b.top k a w (f.near u _ hz) e
  exact fun _ _ e g j => b.bottom k l r (f.near t _ hz) e g j

theorem bounds {ι : Type} [Fintype ι] (g b : ι → ℝ) (p : ∀ i, 0 < g i) :
    ∃ u v, 0 < u ∧ (∀ i, u ≤ g i) ∧ (∀ i, b i ≤ v) := by
  rcases isEmpty_or_nonempty ι with h|h
  · exact ⟨1,1,one_pos,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  obtain ⟨i,_,l⟩ := univ.exists_min_image g univ_nonempty
  obtain ⟨j,_,r⟩ := univ.exists_max_image b univ_nonempty
  exact ⟨_,_,p i,fun x => l x (mem_univ _),fun x => r x (mem_univ _)⟩

theorem Patch.tree (p : Patch S D₀ a K η) (k : 1 ≤ K) :
    ∃ (X₀ : Finset R3) (f : SpatialTree.Levels X₀) (p q : ↥S.M → Node f),
      ∀ i, Segment S D₀ K i.val (p i) (q i) := by
  choose Z d b using fun i : ↥S.M => p.anchor i.val i.property
  obtain ⟨u,v,pu,lo,hi⟩ := bounds (fun i => d i / 2) (fun i : ↥S.M => S.d i.val)
    (fun i => half_pos (b i).pos)
  obtain ⟨D,s⟩ := Spatial.packing R3 8
  obtain ⟨f,z,w⟩ := SpatialTree.levels (univ.image Z) s pu v
  choose l r t using fun i : ↥S.M => (b i).segment (f:=f) k i.property
    (mem_image_of_mem Z (mem_univ i)) (z.trans (lo i)) ((hi i).trans w)
  exact ⟨_,f,l,r,t⟩

end
end Voronoi.Clusters
