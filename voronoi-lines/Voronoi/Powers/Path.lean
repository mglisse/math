import Voronoi.Powers.Change
import Voronoi.Clusters.Build

/-!
# A path whose two ends will be tested in the same annulus
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}

structure Segment (S : Sample R3 χ) (m : ℕ) (b : Finset S.label → ℕ)
    (i : Finset S.label) (p q₀ : Node f) : Prop where
  low : p ≤ q₀
  first : ∀ x ∈ i, p.Near 32 (top S m b i) (S.Q i x)
  last : ∀ x ∈ i, q₀.Near 32 (S.d i) (S.Q i x)

theorem fits (mi : i ∈ S.M) (mx : x ∈ i) (mz : S.Q i x ∈ X₀)
    {t : ℕ} (ht : t ≤ f.top) (dl : S.d i ≤ d)
    (lo : f.scale t ≤ d) (hi : d ≤ 16*f.scale t) (y) (my : y ∈ i) :
    (f.node mz ht).Near 32 d (S.Q i y) := by
  refine ⟨lo,by change 2*d ≤ 32*f.scale t; linarith only [hi],?_⟩
  have v := f.near t _ mz
  rw [dist_comm] at v
  have u : dist (S.Q i y) (S.Q i x) ≤ S.d i := (S.s.mark _ mi).spread _ my _ mx
  change dist (S.Q i y) (f.point t (S.Q i x)) ≤ _
  linarith only [v,u,dl,lo,dist_triangle (S.Q i y) (S.Q i x) (f.point t (S.Q i x))]

theorem segment (mi : i ∈ S.M) (mx : x ∈ i) (mz : S.Q i x ∈ X₀)
    (lo : f.scale 0 ≤ S.d i) (hi : top S m b₀' i ≤ f.scale f.top) :
    ∃ p q₀ : Node f, Segment S m b₀' i p q₀ := by
  have a₀ : 16*S.d i ≤ top S m b₀' i := by
    have d := S.positive_d _ mi
    unfold top
    apply mul_le_mul_of_nonneg_right _ d.le
    linarith only [above m (b₀' i),base (b₀' i+m)]
  have l : S.d i ≤ top S m b₀' i := by linarith only [a₀,S.positive_d _ mi]
  obtain ⟨t,ht,lt,rt⟩ := f.select lo (l.trans hi)
  obtain ⟨u,hu,lu,ru⟩ := f.select (lo.trans l) hi
  have le : t ≤ u := f.strict.le_iff_le.mp (by linarith only [lt,a₀,ru])
  exact ⟨_,_,Node.subtree mz ht le hu,fits mi mx mz hu l lu ru,fits mi mx mz ht le_rfl lt rt⟩

theorem tree (S : Sample R3 χ) (m : ℕ) (b : Finset S.label → ℕ) :
    ∃ (X₀ : Finset R3) (f : SpatialTree.Levels X₀) (p q : ↥S.M → Node f),
      ∀ i, Segment S m b i.val (p i) (q i) := by
  obtain ⟨x,h⟩ := S.choose_role 0
  let Z := fun i : ↥S.M => S.Q i.val (x i.val)
  obtain ⟨u,v,pu,lo,hi⟩ := Clusters.bounds (fun i : ↥S.M => S.d i.val)
    (fun i => top S m b i.val) (fun i => S.positive_d _ i.property)
  obtain ⟨D,s⟩ := Spatial.packing R3 8
  obtain ⟨f,z,w⟩ := SpatialTree.levels (univ.image Z) s pu v
  choose p q t using fun i : ↥S.M => segment (f:=f) i.property (h _ i.property).1
    (mem_image_of_mem Z (mem_univ i)) (z.trans (lo i)) ((hi i).trans w)
  exact ⟨_,f,p,q,t⟩

theorem Segment.inside (a₀ : Segment S m b₀' i p q₀)
    (left : p ≤ Z₀) (right : Z₀ ≤ q₀) (mx : x ∈ i) :
    S.d i ≤ 16*Z₀.radius ∧ Z₀.radius ≤ top S m b₀' i ∧
    dist Z₀.center (S.Q i x) ≤ 50*Z₀.radius := by
  have g : q₀.radius ≤ Z₀.radius := f.grow right.1
  have u : Z₀.radius ≤ p.radius := f.grow left.1
  have h := a₀.last _ mx
  have v : S.d i ≤ 16*Z₀.radius := by linarith only [g,h.2.1]
  refine ⟨v,u.trans (a₀.first _ mx).1,?_⟩
  have near : dist Z₀.center q₀.center ≤ 2*Z₀.radius := Node.close right
  linarith only [v,near,h.2.2,dist_triangle_right Z₀.center (S.Q i x) q₀.center]

end
end Voronoi.Powers
