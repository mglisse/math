import Voronoi.GuardGrid.Pack

/-!
# From disjoint intervals of groups to rows of witnesses
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}
variable {g : ι → ι} {w : E → ℕ}

variable {κ : Type} {T : Finset κ} {a₀ : κ → ι}

variable {γ : Type} [LinearOrder κ] [Fintype κ] [Fintype γ] [Nonempty γ] {h : κ → γ → ι}

namespace Network
variable (c : Network f M P d β G α g)
include c

theorem rows (pack : Packing E ((2+2/α)*512/α) D)
    (inside : ∀ i e, h i e ∈ M)
    (different : ∀ i j, i ≠ j → ∀ u v, g (h i u) ≠ g (h j v))
    (sorted : ∀ i j, i < j → ∀ u v, w (P (g (h i u))) < w (P (g (h j v)))) :
    Rows f w univ (fun i => univ.image (fun e => P (h i e)))
      (fun i => univ.image (fun e => P (g (h i e)))) (D*2+1) := by
  let e := Classical.arbitrary γ
  refine ⟨⟨fun i _ => ⟨_,mem_image_of_mem (fun u => P (g (h i u))) (mem_univ e)⟩,
    fun i _ => image_subset_iff.mpr (fun u _ => c.inside _ (c.mem _ (inside _ _))),?_⟩,
    fun i _ => ⟨_,mem_image_of_mem (fun u => P (h i u)) (mem_univ e)⟩,
    fun i _ => image_subset_iff.mpr (fun u _ => c.inside _ (inside _ _)),?_,?_⟩
  · intro i _ j _ l y hy z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact sorted _ _ l u v
  · intro z
    apply card_le_one.mpr
    intro i hi j hj
    by_contra x
    have d := c.apart (inside i e) (inside j e) (different i j x _ _)
    have a := (mem_filter.mp hi).2 _ (mem_image_of_mem _ (mem_univ e))
    have b := (mem_filter.mp hj).2 _ (mem_image_of_mem _ (mem_univ e))
    have eq : P (h i e) = P (h j e) := by
      simpa only [f.first] using a.trans b.symm
    rw [eq,dist_self] at d
    exact d.not_ge (mul_nonneg c.low.le ((c.pos _ (inside i e)).le.trans (le_max_left _ _)))
  intro t z
  let V := fun i => univ.image (fun e => P (h i e))
  let W := fun i => univ.image (fun e => P (g (h i e)))
  let B := univ.filter (splitRow f V W t z)
  have pick (i) (m : i ∈ B) :
      ∃ u, ¬(f.point t (P (h i u)) = z ↔ f.point t (P (g (h i u))) = z) := by
    obtain ⟨x,hx,y⟩ := (mem_filter.mp m).2
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ⟨u,y _ (mem_image_of_mem (fun u => P (g (h i u))) (mem_univ u))⟩
  choose! u a using pick
  refine c.bound (T:=B) (a₀:=fun i => h i (u i)) pack ?_ (fun _ _ => inside _ _) a
  intro i _ j _ eq
  exact Classical.byContradiction (fun n => different i j n _ _ eq)

end Network

end
end Voronoi.GuardGrid
