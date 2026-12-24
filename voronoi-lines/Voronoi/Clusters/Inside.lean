import Voronoi.Clusters.Build

/-!
# Comparison of radii along the common part of two paths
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

def allowance (K d : ℝ) := 200*K*d

namespace Segment

variable (b : Segment S D₀ K i p q₀)
include b

theorem large (l : p ≤ Z₀) : 200*K*allowance K Z₀.radius ≤ S.d i := by
  have v : Z₀.radius ≤ p.radius := f.grow (Node.higher l)
  have w := mul_le_mul_of_nonneg_left v (sq_nonneg K)
  have t := mul_nonneg (sq_nonneg K) Z₀.pos.le
  unfold allowance
  have h := b.top
  unfold base at h
  linarith only [h,w,t]

theorem near (k : 1 ≤ K) (l : Z₀ ≤ q₀) (e : S.Hit i x u) (m : D₀ x) (n : D₀ u) :
    ‖S.Q i u-S.Q i x‖ ≤ allowance K Z₀.radius ∧
    dist (S.Q i x) Z₀.center ≤ allowance K Z₀.radius/2 := by
  obtain ⟨a,y⟩ := b.bottom e m n
  have w := (a.near x (.inl rfl)).2.2
  have h : q₀.radius ≤ Z₀.radius := f.grow (Node.higher l)
  have z : dist q₀.center Z₀.center ≤ 2*Z₀.radius := by
    rw [dist_comm]; exact Node.close l
  have u₁ := mul_le_mul_of_nonneg_left h (zero_le_one.trans k)
  have u₂ := mul_le_mul_of_nonneg_right k Z₀.pos.le
  change ShortPairs.length S i x u ≤ _ ∧ _
  unfold allowance
  constructor
  · linarith only [y,u₁,u₂,Z₀.pos]
  linarith only [y,u₁,u₂,Z₀.pos,z,w,dist_triangle (S.Q i x) q₀.center Z₀.center]

end Segment

theorem Chart.radius (b : Chart S D₀ a t K η δ B)
    {p' q' : Node f} (g : Segment S D₀ K i p q₀) (h : Segment S D₀ K j p' q')
    (l : p ≤ Z₀) (r : Z₀ ≤ q₀) (l' : p' ≤ Z₀) (r' : Z₀ ≤ q')
    (e : S.Hit i x y) (d : S.Hit j x y) (m : D₀ x) : S.r j ≤ 64*S.r i := by
  obtain ⟨u,v,s,w,mu,mv,facing,shared⟩ := b.faces e d m
  have k := b.setup.big
  obtain ⟨si,near⟩ := g.near k r s m mu
  obtain ⟨sj,next⟩ := h.near k r' w m mv
  have shift : ‖S.Q i x-S.Q j x‖ ≤ allowance K Z₀.radius := by
    rw [← dist_eq_norm]
    rw [dist_comm] at next
    linarith only [dist_triangle (S.Q i x) Z₀.center (S.Q j x),near,next]
  refine (ShortPairs.radius b.setup.toMeasurements e.mem d.mem e.left d.left s.right w.right
    (b.setup.normals i e.mem x e.left j d.mem x d.left) facing k
    (b.width s m mu) (b.width w m mv) si sj shift (g.large l) (h.large l') ?_).le
  by_cases n : D₀ y
  · exact .inl (shared n)
  refine .inr ⟨y,e.right,d.right,?_,length_pos e⟩
  change _ ≤ ShortPairs.length S i x y
  linarith only [g.large l,b.sep e (fun t => n t.2)]

end
end Voronoi.Clusters
