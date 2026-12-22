import Voronoi.Endpoint.Inspect

/-!
# Local reading for a pair of comparable spatial orders
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}

namespace Grid

variable (g : Grid p)


theorem read (k : 1 ≤ K) (near : dist (p x i) (p x l) ≤ 4*K*g.rad t)
    (level : t ≤ g.meet x i j) :
    ∃ a ∈ g.inspect K x l t, min (g.time x i) (g.time x j) ≤ a ∧
      a ≤ max (g.time x i) (g.time x j) := by
  obtain ⟨a,m,b⟩ := g.tip (x := x) (t := t-1) (i := i) (j := j) (fun u => by
    have := g.le.mpr u
    omega)
  refine ⟨a,mem_biUnion.mpr ⟨_,mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ i),?_⟩,m⟩,b⟩
  have grow : g.rad t ≤ 2*g.rad (t-1) := by
    cases t with
    | zero => simp only [Nat.zero_sub]; linarith only [g.pos 0]
    | succ t => simpa only [Nat.add_sub_cancel] using (g.double t).le
  have v := mul_le_mul_of_nonneg_left grow (show 0 ≤ 4*K by linarith)
  linarith only [g.near x (t-1) i,dist_triangle (g.center x (t-1) i) (p x i) (p x l),v,near]

def board (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p B K) :
    Board g.time B (D*2*2) where
  level := g.meet
  triangle := g.triangle
  symm := g.symm
  Near x u i r := dist (p x i) (p x u) ≤ 4*K*g.rad r
  sample := g.inspect K
  small := g.small pack
  read := fun _ _ _ _ _ => g.read k
  transfer := by
    intro x y i j u v r a
    have l := g.diameter (g.le.mp a)
    have m := mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ K)
    have z := g.pos r
    have d := cmp y x i j u.symm v.symm
    rw [dist_comm (p x j) (p x i),dist_comm (p y j) (p y i)]
    constructor
    · nlinarith only [k,l,z]
    · linarith only [m,d]

end Grid

end
end Voronoi.Endpoint
