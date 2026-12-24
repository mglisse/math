import Voronoi.Tilted.Path

/-!
# Paths down to the actual length of a short chord
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p₀ q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}

theorem track (p : Routes S a t) (e : S.Hit i x y) (l : ShortAt S i x y)
    (mz : S.Q i x ∈ X₀)
    (lo : f.scale 0 ≤ length S i x y) (hi : start t i ≤ f.scale f.top) :
    ∃ p₀ q₀ : Node f, Track S t i p₀ q₀ := by
  have a₀ : length S i x y ≤ S.d i := Aspect.span e.mem e.left e.right
  have b : 16*S.d i ≤ start t i := by
    unfold start
    linarith only [diameter_le p.toMeasurements e.mem,p.pt _ e.mem]
  have c : S.d i ≤ start t i := by linarith only [b,S.positive_d _ e.mem]
  obtain ⟨r,hr,lr,ur⟩ := f.select lo (a₀.trans (c.trans hi))
  obtain ⟨s₀,hs₀,ls₀,us₀⟩ := f.select (lo.trans a₀) (c.trans hi)
  let s := max r s₀
  have hs : s ≤ f.top := max_le hr hs₀
  have ls : f.scale s ≤ S.d i := by
    rw [show s = max r s₀ from rfl, f.grow.map_max]
    exact max_le (lr.trans a₀) ls₀
  have us : S.d i ≤ 16*f.scale s :=
    us₀.trans (mul_le_mul_of_nonneg_left (f.grow (le_max_right ..)) (by norm_num))
  obtain ⟨u,hu,lu,uu⟩ := f.select (lo.trans (a₀.trans c)) hi
  have left : r ≤ s := le_max_left ..
  have right : s ≤ u := f.strict.le_iff_le.mp (by linarith only [ls,uu,b])
  refine ⟨_,_,trail p e l (Node.subtree mz hr (left.trans right) hu)
    (fits e.mem e.left mz hu c lu uu) (Node.subtree mz hs right hu)
    (Node.subtree mz hr left hs) (fits e.mem e.left mz hs le_rfl ls us) ?_⟩
  intro z w
  refine ⟨lr,by change _ ≤ 32*f.scale r; linarith only [ur],?_⟩
  have near := f.near r _ mz
  rw [dist_comm] at near
  have short : dist (S.Q i z) (S.Q i x) ≤ length S i x y := by
    rcases w with rfl|rfl
    · rw [dist_self]; exact (length_pos e).le
    exact (dist_eq_norm ..).le
  change dist (S.Q i z) (f.point r (S.Q i x)) ≤ _
  linarith only [near,lr,short,dist_triangle (S.Q i z) (S.Q i x) (f.point r (S.Q i x))]

theorem tree (p : Routes S a t) :
    ∃ (X₀ : Finset R3) (f : SpatialTree.Levels X₀) (p₁ q₁ : ↥S.M → Node f),
      ∀ i, Track S t i.val (p₁ i) (q₁ i) := by
  choose x y e l using fun i : ↥S.M => p.some_short i.property
  let Z := fun i : ↥S.M => S.Q i.val (x i)
  obtain ⟨u,v,pu,lo,hi⟩ := Clusters.bounds (fun i : ↥S.M => length S i.val (x i) (y i))
    (fun i => start t i.val) (fun i => length_pos (e i))
  obtain ⟨D,s⟩ := Spatial.packing R3 8
  obtain ⟨f,z,w⟩ := SpatialTree.levels (univ.image Z) s pu v
  choose p q t using fun i : ↥S.M => track (f:=f) p (e i) (l i)
    (mem_image_of_mem Z (mem_univ i)) (z.trans (lo i)) ((hi i).trans w)
  exact ⟨_,f,p,q,t⟩

end
end Voronoi.Tilted
