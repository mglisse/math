import Voronoi.Canopy.Pad
import Voronoi.Canopy.Colors
import Voronoi.Ticks.Index

/-!
# A bounded choice of tree and two colors
-/

namespace Voronoi.Canopy

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {a b i j k l : ℤ} {D B h n m t u : ℕ} {K : ℝ}
variable {I J : Finset ι} {g : Net E} {s t' : ι} {p q : ι → E} {w v : ι → ℤ}
variable {lo hi : ι → ℤ}

structure Regions (I : Finset ι) (g : Net E) (p q : ι → E) (lo w hi : ι → ℤ) : Prop where
  mem : ∀ s ∈ I, p s ∈ g.S
  refmem : ∀ s ∈ I, q s ∈ g.S
  span : ∀ s ∈ I, ∀ i, lo s ≤ i → i ≤ hi s → g.Within i
  pad : ∀ s ∈ I, dist (q s) (p s) ≤ Ticks.pow16 (w s)/8 →
    g.cell (p s) (w s) = g.cell (q s) (w s)
  padded : ∀ s ∈ I, ∀ x ∈ g.S, dist x (p s) ≤ Ticks.pow16 (w s)/8 →
    g.cell (p s) (w s) = g.cell x (w s)

theorem Regions.sub (v : Regions I g p q lo w hi) (j : J ⊆ I) :
    Regions J g p q lo w hi :=
  ⟨fun _ a => v.mem _ (j a),fun _ a => v.refmem _ (j a),fun _ a => v.span _ (j a),
   fun _ a => v.pad _ (j a),fun _ a => v.padded _ (j a)⟩

theorem choose (a : Packing E 8 D) (p q : ι → E)
    (bounds : ∀ s ∈ I, lo s ≤ w s ∧ w s ≤ hi s) :
    Sight.Select I (D*2+1) (fun J => ∃ g, Regions J g p q lo w hi) := by
  rcases I.eq_empty_or_nonempty with z|u
  · exact .inl z
  let S := I.image p ∪ I.image q
  have pm (s) (m : s ∈ I) : p s ∈ S := mem_union_left _ (mem_image_of_mem _ m)
  have qm (s) (m : s ∈ I) : q s ∈ S := mem_union_right _ (mem_image_of_mem _ m)
  obtain ⟨x,_,l⟩ := exists_min_image I lo u
  obtain ⟨y,_,r⟩ := exists_max_image I hi u
  obtain ⟨F,v,c⟩ := nets a (S:=S) ⟨_,pm _ u.choose_spec⟩ (lo x) (hi y)
  choose! f b h using fun s m => c _ (pm s m) (w s)
    ((l s m).trans (bounds s m).1) ((bounds s m).2.trans (r s m))
  have small : (I.image f).card ≤ D*2+1 := by
    rw [←card_range (D*2+1)]
    exact card_le_card (image_subset_iff.mpr (fun s m => mem_range.mpr (b s m)))
  apply Sight.select small
  rintro J j ⟨t,z⟩ same
  obtain ⟨mem,low,high⟩ := v (f t)
  refine ⟨F (f t),fun s m => mem.symm ▸ pm s (j m),fun s m => mem.symm ▸ qm s (j m),?_,?_,?_⟩
  · intro s m i left right
    exact ⟨low.le.trans ((l s (j m)).trans left),(right.trans (r s (j m))).trans high⟩
  · intro s m d
    rw [same _ z _ m]
    exact h s (j m) _ (qm s (j m)) d
  intro s m x hx d
  rw [mem] at hx
  rw [same _ z _ m]
  exact h s (j m) _ hx d

def Sparse (I : Finset ι) (w : ι → ℤ) :=
  ∀ s ∈ I, ∀ t ∈ I, w s < w t → w s + 16 ≤ w t

theorem Sparse.sub (a : Sparse I w) (j : J ⊆ I) : Sparse J w :=
  fun _ m _ n => a _ (j m) _ (j n)

theorem sparse (I : Finset ι) (w : ι → ℤ) :
    Sight.Select I 16 (fun J => Sparse J w) := by
  let f s := w s % 16
  have b : I.image f ⊆ Ico (0:ℤ) 16 := by
    apply image_subset_iff.mpr
    intro s _
    rw [mem_Ico]
    unfold f
    omega
  apply Sight.select (show (I.image f).card ≤ 16 by simpa using card_le_card b)
  intro J _ _ same s a t b l
  have h : w s % 16 = w t % 16 := same s a t b
  omega

structure Ready (I : Finset ι) (g : Net E) (p q : ι → E) (lo v w hi : ι → ℤ) (K : ℝ)
    : Prop extends Regions I g p q lo w hi where
  coarse : Apart I g p w K
  fine : Apart I g p v K
  sparse : Sparse I v

theorem Ready.sub (u : Ready I g p q lo v w hi K) (j : J ⊆ I) :
    Ready J g p q lo v w hi K := ⟨u.toRegions.sub j,u.coarse.sub j,u.fine.sub j,u.sparse.sub j⟩

def cost (B D : ℕ) := (16 * (D*2+1) * (D*2+1)) * (B*2+1)

theorem ready (a : Packing E 8 B) (b : Packing (E × ℝ) K D) (p q : ι → E)
    (z : ∀ s ∈ I, lo s ≤ v s ∧ v s ≤ w s ∧ w s ≤ hi s) :
    Sight.Select I (cost B D) (fun J => ∃ g, Ready J g p q lo v w hi K) := by
  apply (choose a p q (fun s m => ⟨(z s m).1.trans (z s m).2.1,(z s m).2.2⟩)).next
  rintro J j _ ⟨g,u⟩
  apply (colors b u.mem (fun s m => u.span s m (w s)
    ((z s (j m)).1.trans (z s (j m)).2.1) (z s (j m)).2.2)).next
  intro L l _ c
  apply (colors b (u.sub l).mem (fun s m => u.span s (l m) (v s)
    (z s (j (l m))).1 ((z s (j (l m))).2.1.trans (z s (j (l m))).2.2))).next
  intro A h _ f
  exact (sparse A v).map fun _ i _ s =>
    ⟨g,u.sub ((i.trans h).trans l),c.sub (i.trans h),f.sub i,s⟩

end
end Voronoi.Canopy
