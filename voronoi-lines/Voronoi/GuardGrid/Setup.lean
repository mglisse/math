import Voronoi.Anchors.Choose

/-!
# Windows around protected contacts on a nested grid
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}

/-- A hierarchy chosen so that every marked point has its relevant
neighborhood in a single cell, starting at an appropriate scale. -/
def Padded (f : Grid A) (M : Finset ι) (P : ι → E) (d : ι → ℝ) :=
  ∀ i ∈ M, ∀ j ∈ M, dist (P i) (P j) ≤ 2*d i →
    ∀ t, 512*d i < f.scale t → f.point t (P i) = f.point t (P j)

/-- G i q says that q is protected at i. The only required consequence
of protection is the comparison of bands in a small ball. -/
structure Scene (f : Grid A) (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (β : ι → ℤ) (G : ι → E → Prop) (α : ℝ) : Prop where
  inside : ∀ i ∈ M, P i ∈ A
  pos : ∀ i ∈ M, 0 < d i
  padded : Padded f M P d
  low : 0 < α
  high : α ≤ 1/100
  comparable : ∀ i ∈ M, ∀ j ∈ M, d i - d j ≤ dist (P i) (P j)
  band : ∀ i ∈ M, ∀ j ∈ M, dist (P i) (P j) ≤ α * max (d i) (d j) → β i = β j
  contact : ∀ i ∈ M, ∀ q, G i q → dist (P i) q ≤ d i
  safe : ∀ i ∈ M, ∀ q, G i q → ∀ j ∈ M, dist (P j) q ≤ 5*α*d i →
    β j ≤ β i ∧ d j ≤ 5*α*d i

/-- A small neighborhood fanned out to the full extent of the cells
it meets, up to scale α d i. -/
def Window (f : Grid A) (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (G : ι → E → Prop) (α : ℝ) (i j : ι) : Prop :=
  ∃ q, G i q ∧ ∃ l ∈ M, dist (P l) q ≤ α*d i ∧
    (l = j ∨ ∃ t, f.scale t ≤ α*d i ∧ f.point t (P l) = f.point t (P j))

theorem Window.saturate (w : Window f M P d G α i j)
    (s : f.scale t ≤ α*d i) (e : f.point t (P j) = f.point t (P l)) :
    Window f M P d G α i l := by
  obtain ⟨q,h,v,m,c,x⟩ := w
  refine ⟨q,h,v,m,c,.inr ?_⟩
  rcases x with rfl|⟨a,p,r⟩
  · exact ⟨_,s,e⟩
  rcases le_total a t with u|u
  · exact ⟨t,s,(f.coarser u r).trans e⟩
  exact ⟨a,p,r.trans (f.coarser u e)⟩

theorem Window.bounds (w : Window f M P d G α i j) (c : Scene f M P d β G α)
    (h : i ∈ M) (m : j ∈ M) :
    β j ≤ β i ∧ d j ≤ 5*α*d i ∧ dist (P i) (P j) ≤ 2*d i := by
  obtain ⟨q,g,l,p,a,e⟩ := w
  have tight : dist (P j) q ≤ 5*α*d i := by
    rcases e with rfl|⟨t,u,y⟩
    · linarith only [a,dist_nonneg (x:=P l) (y:=q)]
    have n := f.near t (P l) (c.inside l p)
    rw [y] at n
    linarith only [u,n,a,f.near t (P j) (c.inside j m),dist_triangle_left (P j) (P l) (f.point t (P j)),
      dist_triangle (P j) (P l) q]
  obtain ⟨u,v⟩ := c.safe _ h _ g _ m tight
  exact ⟨u,v,by linarith only [tight,c.contact _ h _ g,c.pos _ h,dist_triangle_right (P i) (P j) q,
    mul_le_mul_of_nonneg_right c.high (c.pos _ h).le]⟩

end
end Voronoi.GuardGrid
