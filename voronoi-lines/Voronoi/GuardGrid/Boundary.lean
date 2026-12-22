import Voronoi.GuardGrid.Link

/-!
# A crossing group either meets a packing bound or covers the cell
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}
variable {g : ι → ι} {w : E → ℕ}

def Local (f : Grid A) (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (α : ℝ) (g : ι → ι) (t : ℕ) (z : E) (i : ι) :=
  ∃ l ∈ M, g l = g i ∧ f.scale t ≤ 512*d l ∧ dist (P l) z ≤ (2+2/α) * f.scale t

def Covers (f : Grid A) (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (G : ι → E → Prop) (α : ℝ) (g : ι → ι) (t : ℕ) (z : E) (i : ι) :=
  ∃ u ∈ M, f.point t (P u) = z ∧ g u = g i ∧ ∃ v ∈ M, g v = g i ∧
    ∀ l ∈ M, f.point t (P l) = z → Window f M P d G α v l

namespace Network
variable (c : Network f M P d β G α g)
include c

theorem crossing (h : i ∈ M)
    (e : ¬(f.point t (P i) = z ↔ f.point t (P (g i)) = z)) :
    Local f M P d α g t z i ∨ Covers f M P d G α g t z i := by
  obtain ⟨u,m,v,l,s,x,y,r⟩ := c.crosses _ h (fun u => f.point t (P u) = z) e
  have q : g v = g i := (c.same u m v l s).symm.trans r
  have a : dist (P u) z ≤ 2*f.scale t := by
    rw [← x,dist_comm]
    exact f.near t _ (c.inside _ m)
  by_cases b : f.scale t ≤ 512*d u
  · exact .inl ⟨u,m,r,b,a.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg (by norm_num) c.low.le)) (f.pos _).le)⟩
  have t0 := c.level m l s (t:=t) (fun d => y (d.symm.trans x))
  have p : d u < d v := by
    by_contra! h
    rw [max_eq_left h] at t0
    exact b t0
  have dv := c.short m l s
  rw [max_eq_right p.le] at t0 dv
  rcases le_total (α*d v) (f.scale t) with small|large
  · refine .inl ⟨v,l,q,t0,?_⟩
    have d := (le_div_iff₀' c.low).mpr small
    rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
    linarith only [a,d,dv,dist_triangle_left (P v) z (P u),dist_comm z (P u)]
  have w : Window f M P d G α v u := by
    rcases s.2 with near|w|w
    · rw [max_eq_right p.le] at near
      have g := c.comparable v l u m
      rw [dist_comm] at g
      exfalso
      linarith only [g,near,large,lt_of_not_ge b,c.pos _ l,mul_le_mul_of_nonneg_right c.high (c.pos _ l).le]
    · exfalso
      linarith only [p,(w.bounds c.toScene m l).2.1,c.pos _ m,
        mul_le_mul_of_nonneg_right c.high (c.pos _ m).le]
    exact w
  exact .inr ⟨u,m,x,r,v,l,q,fun _ _ d => w.saturate large (x.trans d.symm)⟩

end Network

end
end Voronoi.GuardGrid
