import Voronoi.SpotGrid.Grid

/-!
# The contact order is a traversal in the induced grid
-/

namespace Voronoi.SpotGrid

open Finset Exponent Exponent.Spatial Exponent.Count Anchors Orders.Space FourthGrid
open scoped Classical
noncomputable section

variable {E α ι : Type} [MetricSpace E] {S : Finset E}
variable {f : Anchors.Grid S} {x y z : E} {t s D b C h m : ℕ}
variable {w : E → ℕ} {u : ι → E} {flags : ℕ → E → Bool}
variable {G : ℝ} {A : α × α → Finset ι} {U : Finset (α × α)}

variable {a : s < 4}

theorem even (f : Anchors.Grid S) (a : s < 4) (flags : ℕ → E → Bool) (x : E) (t : ℕ) :
    (Spots.parts f a flags).point (2*t) x = (f.point (Spots.layer 4 s t) x,false) := by
  simp [Spots.parts,Spots.tag,show (2*t+1)/2 = t by omega]

theorem ranks (z : Compatible (Spots.parts f a flags) 0 w) :
    Anchors.Ranks (grid f a) 0 (w ∘ point.symm) := by
  constructor
  · intro x h y k
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp k
    simp only [Function.comp_apply,Equiv.symm_apply_apply,boxes,Grid.first,Equiv.apply_eq_iff_eq,
      Equiv.symm_apply_apply]
    exact ⟨fun e => (Spots.parts f a flags).first hx hy ((z.ties _ hx _ hy).mp e),
      fun e => congrArg w e⟩
  intro t _ x h y k b m l r d
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp k
  obtain ⟨b,hb,rfl⟩ := mem_image.mp m
  simp only [Function.comp_apply,boxes,grid,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] at l r d ⊢
  have v := z.between (2*t) (Nat.zero_le _) x hx y hy b hb l r
  simp only [even,Prod.mk.injEq,and_true] at v
  exact v d

end
end Voronoi.SpotGrid
