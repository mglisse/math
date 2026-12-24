import Voronoi.Clusters.Tests

/-!
# The coarse and fine ends of the path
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

def base (K : ℝ) := 100000*K^2
def cost (K : ℝ) := 32*base K

theorem base_big (b : 1 ≤ K) : 1 ≤ base K := by
  unfold base
  nlinarith only [b]

theorem cost_big (b : 1 ≤ K) : 1 ≤ cost K := by
  unfold cost
  linarith only [base_big b]

theorem cost_low (b : 1 ≤ K) : 64*K ≤ cost K := by
  unfold cost base
  nlinarith only [b]

structure Segment (S : Sample R3 χ) (D₀ : S.label → Prop) (K : ℝ) (i : Finset S.label)
    (p q₀ : Node f) : Prop where
  low : p ≤ q₀
  top : base K*p.radius ≤ S.d i
  high : ∀ ⦃x y⦄, S.Hit i x y → Entry S i x y (cost K) (S.d i) p
  bottom : ∀ ⦃x y⦄, S.Hit i x y → D₀ x → D₀ y →
    Entry S i x y (cost K) (ShortPairs.length S i x y) q₀ ∧
    ShortPairs.length S i x y ≤ 32*K*q₀.radius

namespace Anchor

variable (b : Anchor S D₀ K i Z d)
include b

theorem lo (pk : 1 ≤ K) : d/2 ≤ S.d i / base K := by
  have v := base_big pk
  rw [le_div_iff₀ (one_pos.trans_le v)]
  unfold base
  linarith only [b.small,mul_pos (sq_pos_of_pos (one_pos.trans_le pk)) b.pos]

theorem top (k : 1 ≤ K) (l : p.radius ≤ S.d i / base K)
    (h : S.d i/base K ≤ 16*p.radius) (z : dist p.center Z ≤ 2*p.radius)
    (e : S.Hit i x y) : Entry S i x y (cost K) (S.d i) p := by
  have pk : 0 < base K := one_pos.trans_le (base_big k)
  have pd := S.positive_d i e.mem
  have u := l.trans (div_le_self pd.le (base_big k))
  have w := (div_le_iff₀ pk).mp h
  refine ⟨e,Aspect.span e.mem e.left e.right,?_⟩
  intro v g
  have m : v ∈ i := e.mem_of g
  rw [dist_comm] at z
  exact ⟨u,by unfold cost; linarith only [w],
    by linarith only [u,dist_triangle (S.Q i v) Z p.center,b.all _ m,z]⟩

theorem bottom (k : 1 ≤ K) (l : q₀.radius ≤ d/2) (h : d/2 ≤ 16*q₀.radius)
    (z : dist q₀.center Z ≤ 2*q₀.radius) (e : S.Hit i x y) (m : D₀ x) (n : D₀ y) :
    Entry S i x y (cost K) (ShortPairs.length S i x y) q₀ ∧
    ShortPairs.length S i x y ≤ 32*K*q₀.radius := by
  obtain ⟨a,u,v⟩ := b.span e m n
  have w : ShortPairs.length S i x y ≤ 32*K*q₀.radius := by
    linarith only [u,mul_le_mul_of_nonneg_left h (zero_le_one.trans k)]
  refine ⟨⟨e,le_rfl,?_⟩,w⟩
  intro t r
  have near : dist (S.Q i t) Z ≤ 2*ShortPairs.length S i x y := by
    rcases r with rfl|rfl
    · exact v
    rw [length_comm]
    exact (b.span e.symm n m).2.2
  rw [dist_comm] at z
  exact ⟨by linarith only [l,a,b.pos],
    by linarith only [w,mul_le_mul_of_nonneg_right (cost_low k) q₀.pos.le],
    by linarith only [near,dist_triangle (S.Q i t) Z q₀.center,z,l,a]⟩

end Anchor

end
end Voronoi.Clusters
