import Voronoi.Endpoint.Ancestry

/-!
# Bounded width across a cell and bounded branching in the product
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Grid

variable (g : Grid p)

variable [Fintype ι]

theorem within_mark (h : dist (p x i) (p x j) ≤ 8*K*g.rad t) :
    g.center x t i ∈ g.within K x j (t+1) := by
  refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),?_⟩
  simp only [Nat.add_sub_cancel]
  linarith only [g.near x t i,dist_triangle (g.center x t i) (p x i) (p x j),h]

theorem within_card (pack : Packing E (8*K+2) D) (x : α) (j : ι) (t : ℕ) :
    (g.within K x j t).card ≤ D*2 := by
  refine g.count pack _ (p x j) (x := x) (t := t-1) ?_ (fun _ m => (mem_filter.mp m).2)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  exact ⟨i,rfl⟩

theorem across (pos : 1 ≤ K) (cmp : Comparable p A K)
    (m : i ∈ A e) (l : j ∈ A e)
    (h : g.center (side a e) t i = g.center (side a e) t j) :
    g.center (side (!a) e) t i ∈ g.within K (side (!a) e) j (t+1) := by
  have b : dist (p (side (!a) e) i) (p (side (!a) e) j) ≤
      K*dist (p (side a e) i) (p (side a e) j) := by
    cases a with
    | false => exact cmp _ _ _ _ (.inr m) (.inr l)
    | true => exact cmp _ _ _ _ (.inl m) (.inl l)
  apply g.within_mark
  have p := mul_le_mul_of_nonneg_left (g.diameter h) (by linarith : 0 ≤ K)
  nlinarith only [p,b,show 0 ≤ K*g.rad t by have := g.pos t; positivity]

def box (K : ℝ) (e : α × α) (j : ι) (t : ℕ) :=
  g.within K e.1 j t ×ˢ g.within K e.2 j t

theorem box_card (pack : Packing E (8*K+2) D) (e : α × α) (j : ι) (t : ℕ) :
    (g.box K e j t).card ≤ (D*2)^2 := by
  rw [box,card_product,sq]
  exact Nat.mul_le_mul (g.within_card pack _ _ _) (g.within_card pack _ _ _)

theorem subcell (pos : 1 ≤ K) (t0 : 0 < t)
    (h : g.center x t i = g.center x t j) :
    g.center x (t-1) i ∈ g.within K x j t := by
  cases t with
  | zero => omega
  | succ t =>
    apply g.within_mark
    have d := g.diameter h
    rw [g.double] at d
    nlinarith only [d,g.pos t,pos]

theorem subbox (pos : 1 ≤ K) (t0 : 0 < t)
    (h : g.duo e t i = g.duo e t j) :
    g.duo e (t-1) i ∈ g.box K e j t := mem_product.mpr
  ⟨g.subcell pos t0 (g.project h false),g.subcell pos t0 (g.project h true)⟩

theorem branching [Fintype α] (pos : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (A : α × α → Finset ι) : Plot.Branching (Fork g A) ((D*2)^2) := by
  intro v
  refine le_trans ?_ (g.box_card pack v.edge v.key v.level)
  refine card_le_card_of_injOn (fun u : Fork g A => g.duo v.edge (v.level-1) u.key)
    (fun u m => g.subbox pos v.pos (Fork.same_cell (mem_filter.mp m).2.lt.le)) ?_
  intro u m w h e
  have x := (mem_filter.mp m).2
  have y := (mem_filter.mp h).2
  apply Fork.children x y
  rw [Fork.place,Fork.place,Fork.same_edge x.lt.le,Fork.same_edge y.lt.le]
  exact congrArg (Prod.mk v.edge) e

end Grid

end
end Voronoi.Endpoint
