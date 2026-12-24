import Voronoi.Clusters.Role

/-!
# From the shape of the contact set to a common role on each piece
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

def Selected (K η : ℝ) (S : Sample R3 χ) := ∀ i ∈ S.M,
  Large S K i ∧ ∃ x y z, Cut S K η i x y z

theorem Cut.sub (b : Cut S K η i x y z) {U} (m : U ⊆ S.M) (h : i ∈ U) :
    Cut (S.within U m) K η i x y z :=
  ⟨⟨⟨h,b.hit.left,b.hit.right,b.hit.ne⟩,fun _ _ g => b.least ⟨m g.mem,g.left,g.right,g.ne⟩⟩,
    b.mem,b.tiny,b.cap,b.big,b.rest⟩

theorem build (l : ∀ i ∈ S.M, Large S K i)
    (b : ∀ i ∈ S.M, ∃ x y z, Cut S K η i x y z ∧ Away S z = D₀) :
    Patches (2*K) η S := by
  obtain ⟨a,p,w⟩ := Paths.measurements (S:=S) (d₀:=S.d) (h₀:=fun i => Visits.width S i i)
    (fun i m => ⟨rfl,Visits.measured i (card_pos.mp (by rw [S.s.size i m]; omega))⟩)
  refine ⟨D₀,a,_,⟨?_,?_,?_,?_,?_,?_⟩,p⟩
  · intro i h
    obtain ⟨x,y,z,c,rfl⟩ := b i h
    exact ⟨_,_,c.anchor⟩
  · intro i u v e
    obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
    exact c.one e
  · intro i u v e
    obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
    exact c.sep e
  · intro i h u _ _
    obtain ⟨x,y,z,c,rfl⟩ := b i h
    exact c.mate u
  · intro i u v e
    obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
    exact fun m n => (c.rest _ (c.keep e.left m) _ (c.keep e.right n)).trans c.tiny
  intro i u v e
  obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
  exact c.width p (w _ e.mem).1 (l i e.mem) e

theorem selected (h : Guard.Bound (χ:=χ) (Patches (2*K) η)) :
    Guard.Bound (χ:=χ) (Selected K η) := by
  refine h.partition 4 ?_
  intro S s
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x y z b using fun i m => (s i m).2
  let c := S.color ∘ z
  refine ⟨_,c,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fin]; exact Nat.add_le_add_right S.small 2
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine build (D₀:=Away S (z i)) (fun _ m => (s _ (sub m)).1) ?_
  intro j l
  refine ⟨_,_,_,(b _ (sub l)).sub sub l,?_⟩
  funext u
  change (S.color u ≠ c j) = (S.color u ≠ c i)
  rw [(mem_fiber.mp l).2]

end
end Voronoi.Clusters
