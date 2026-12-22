import Voronoi.Anchors.Choose

/-!
# Ordered representatives give simultaneous annuli for all contacts
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι α β : Type} [MetricSpace E] {S T U A : Finset E} {x y z : E}
variable {K R : ℝ} {D B h n m t u k r : ℕ}
variable {f : Grid S} {M L : Finset ι} {V : ι → Finset E} {d : ι → ℝ}
variable {p g : ι → E} {i j : ι} {b : Option E}
open Voronoi.Orders.Space
variable {κ : Type} [LinearOrder κ] [Fintype κ] [Fintype β] [Nonempty β]
variable {w : E → ℕ} {a : κ → β → ι}

def contacts (V : ι → Finset E) (a : κ → β → ι) (k : κ) :=
  univ.biUnion (fun e => V (a k e))

omit [MetricSpace E] [LinearOrder κ] [Fintype κ] [Nonempty β] in
theorem mem_contacts {k : κ} {e : β} (p : x ∈ V (a k e)) :
    x ∈ contacts V a k := mem_biUnion.mpr ⟨e,mem_univ _,p⟩

theorem anchors (layer : Layer f M V d g) (tiles : Tiles f M V d)
    (wide : ∀ i ∈ M, 0 < width (V i))
    (inside : ∀ k e, a k e ∈ M) (sorted : ∀ k l, k < l → ∀ u v, w (g (a k u)) < w (g (a l v))) :
    Rows f w univ (contacts V a) (fun k => univ.image (fun e => g (a k e))) 1 := by
  let e := Classical.arbitrary β
  have rep (k) (u) : g (a k u) ∈ S := by
    obtain ⟨i,m,v⟩ := layer.rep _ (inside k u)
    exact tiles.sub _ m v
  refine ⟨⟨fun k _ => ⟨_,mem_image_of_mem (fun u => g (a k u)) (mem_univ e)⟩,
    fun k _ => image_subset_iff.mpr (fun u _ => rep k u),?_⟩,?_,?_,?_,?_⟩
  · intro t _ u _ l y hy z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp hz
    exact sorted t u l v r
  · intro k _
    obtain ⟨x,hx⟩ := tiles.full _ (inside k e)
    exact ⟨_,mem_contacts hx⟩
  · intro k _
    exact biUnion_subset.mpr fun u _ => tiles.sub _ (inside k u)
  · intro z
    apply card_le_one.mpr
    intro k hk _ _
    have c := (mem_filter.mp hk).2
    exfalso
    refine (wide _ (inside k e)).not_ge (width_le le_rfl ?_)
    intro x hx y hy
    have q : x = y := by simpa only [f.first] using
      (c _ (mem_contacts (k:=k) (e:=e) hx)).trans (c _ (mem_contacts (k:=k) (e:=e) hy)).symm
    rw [q,dist_self]
  intro t z
  let B := univ.filter (splitRow f (contacts V a) (fun k => univ.image (fun u => g (a k u))) t z)
  have pick (k) (h : k ∈ B) : ∃ u, Across f V g t z (a k u) := by
    obtain ⟨x,m,v⟩ := (mem_filter.mp h).2
    obtain ⟨u,_,p⟩ := mem_biUnion.mp m
    exact ⟨u,x,p,v _ (mem_image_of_mem (fun u => g (a k u)) (mem_univ u))⟩
  have no (k) (hk : k ∈ B) (l) (hl : l ∈ B) (lt : k < l) : False := by
    obtain ⟨u,p⟩ := pick _ hk
    obtain ⟨v,q⟩ := pick _ hl
    exact (sorted _ _ lt u v).ne (congrArg w
      (layer.unique _ _ _ (inside k u) _ (inside l v) p q))
  exact card_le_one.mpr fun _ u _ v =>
    le_antisymm (le_of_not_gt (no _ v _ u)) (le_of_not_gt (no _ u _ v))

end
end Voronoi.Anchors
