import Voronoi.GuardGrid.Groups

/-!
# Two ways to join marks in the same band
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}
variable {g : ι → ι} {w : E → ℕ}

def Link (f : Grid A) (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (β : ι → ℤ) (G : ι → E → Prop) (α : ℝ) (i j : ι) : Prop :=
  β i = β j ∧ (dist (P i) (P j) ≤ α * max (d i) (d j) ∨
    Window f M P d G α i j ∨ Window f M P d G α j i)

theorem Link.symm (e : Link f M P d β G α i j) : Link f M P d β G α j i := by
  refine ⟨e.1.symm,?_⟩
  rw [dist_comm,max_comm]
  exact e.2.imp_right Or.symm

structure Network (f : Grid A) (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (β : ι → ℤ) (G : ι → E → Prop) (α : ℝ) (g : ι → ι) : Prop
    extends Scene f M P d β G α, Groups M (Link f M P d β G α) g

theorem Scene.connect (c : Scene f M P d β G α) : ∃ g, Network f M P d β G α g := by
  obtain ⟨g,h⟩ := groups M (L:=Link f M P d β G α) (fun _ _ l => l.symm)
  exact ⟨_,c,h⟩

namespace Network
variable (c : Network f M P d β G α g)

include c

theorem bands (h : i ∈ M) : β i = β (g i) := by
  refine (c.respects i h (fun u => β i = β u) ?_).mp rfl
  intro u _ v _ e
  dsimp only
  rw [e.1]

theorem apart (h : i ∈ M) (l : j ∈ M) (s : g i ≠ g j) :
    α*max (d i) (d j) < dist (P i) (P j) := by
  exact lt_of_not_ge (fun e => s (c.same i h j l ⟨c.band i h j l e,.inl e⟩))

theorem join (h : i ∈ M) (l : j ∈ M) (e : β i = β j)
    (a : G i x) (q : dist (P j) x ≤ α*d i) : g i = g j :=
  c.same i h j l ⟨e,.inr (.inl ⟨x,a,j,l,q,.inl rfl⟩)⟩

theorem short (h : i ∈ M) (l : j ∈ M) (s : Link f M P d β G α i j) :
    dist (P i) (P j) ≤ 2*max (d i) (d j) := by
  rcases s.2 with a|a|a
  · exact a.trans (mul_le_mul_of_nonneg_right (by linarith only [c.high])
      ((c.pos _ h).le.trans (le_max_left _ _)))
  · exact (a.bounds c.toScene h l).2.2.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  rw [dist_comm]
  exact (a.bounds c.toScene l h).2.2.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

theorem level (h : i ∈ M) (l : j ∈ M) (s : Link f M P d β G α i j)
    (u : f.point t (P i) ≠ f.point t (P j)) :
    f.scale t ≤ 512*max (d i) (d j) := by
  have q := c.short h l s
  rcases le_total (d j) (d i) with a|a
  · rw [max_eq_left a] at q ⊢
    exact le_of_not_gt (fun b => u (c.padded i h j l q t b))
  rw [max_eq_right a] at q ⊢
  rw [dist_comm] at q
  exact le_of_not_gt (fun b => u.symm (c.padded j l i h q t b))

end Network

end
end Voronoi.GuardGrid
