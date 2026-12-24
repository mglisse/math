import Voronoi.Lending.Levels

/-!
# Reporting the group of an occupied cell
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Exponent.Spatial Anchors Breadth
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {d t g a : ι → ℝ} {V : ι → Finset E}
variable {x y : E} {i j : ι} {n D : ℕ} {h : ℝ}


/-- Each observation has diameter d. The scale a is constant on a
group, small compared with d there, and much larger than both d
and the requested separation t of every earlier group. -/
structure Layout (M : Finset ι) (V : ι → Finset E) (d t g a : ι → ℝ) (h : ℝ) : Prop where
  size : ∀ i ∈ M, width (V i) = d i
  pos : ∀ i ∈ M, 0 < d i
  ph : 0 < h
  cap : h ≤ 1
  low : ∀ i ∈ M, a i ≤ h*d i
  flat : ∀ i ∈ M, ∀ j ∈ M, g i = g j → a i = a j
  gap : ∀ i ∈ M, ∀ j ∈ M, g i < g j → 2048*d i < a j ∧ 16*t i ≤ a j

namespace Layout
variable (b : Layout M V d t g a h)
include b

theorem sub {U : Finset ι} (s : U ⊆ M) : Layout U V d t g a h :=
  ⟨fun _ m => b.size _ (s m),fun _ m => b.pos _ (s m),b.ph,b.cap,fun _ m => b.low _ (s m),
    fun _ m _ n => b.flat _ (s m) _ (s n),fun _ m _ n => b.gap _ (s m) _ (s n)⟩

theorem full (m : i ∈ M) : (V i).Nonempty := by
  by_contra! h
  have p := b.pos i m
  rw [← b.size _ m,h] at p
  simp [width] at p

variable (p : Claims f M V a 1) (s : ∀ i ∈ M, V i ⊆ A)
  (eq : ∀ i j, a i = a j → p.q i = p.q j)

theorem higher (m : i ∈ M) (n : j ∈ M) (e : g i < g j) :
    128*d i < f.scale (p.q j) := by
  linarith only [(b.gap _ m _ n e).1,p.size j]

include s in
theorem level (m : i ∈ M) (n : j ∈ M) (e : g i < g j) :
    p.q i < p.q j := by
  have u : f.scale (p.q i) ≤ d i := by
    rcases p.small i with r|r
    · rw [r]
      exact bottom_le f (s _ m) (b.pos _ m) (b.size _ m)
    rw [one_mul] at r
    exact (r.trans (b.low _ m)).trans (mul_le_of_le_one_left (b.pos _ m).le b.cap)
  by_contra! z
  linarith only [f.grow z,b.higher p m n e,u,b.pos _ m]

include s eq in
theorem ordered (m : i ∈ M) (n : j ∈ M) (e : p.q i < p.q j) :
    g i < g j := by
  rcases lt_trichotomy (g i) (g j) with l|u|r
  · exact l
  · exact (e.ne (eq _ _ (b.flat _ m _ n u))).elim
  exact (e.not_ge (b.level p s n m r).le).elim

end Layout

end
end Voronoi.Lending
