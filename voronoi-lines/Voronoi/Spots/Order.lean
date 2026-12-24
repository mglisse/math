import Voronoi.Spots.Families
import Voronoi.Anchors.Rows

/-!
# An interval gives a point, disjoint intervals give annuli
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {x y z : E} {v u t k s D a : ℕ} {K R ε : ℝ} {w : E → ℕ}
variable {b : ℕ → E → Bool} {V : ι → Finset E} {T U : Finset ι}


variable {F n B : ℕ} {β : Type}

theorem layouts [Nonempty E] (S : Finset E) (p : Packing E 8 B)
    (mk : 0 < k) (q : Packing E (2*16^k+2) D)
    (pack : Packing E (200*(4*16^k)+2) F) (large : 512 ≤ 16^k * ε)
    (full : ∀ i ∈ T, (V i).Nonempty) (sub : ∀ i ∈ T, V i ⊆ S)
    (pos : ∀ i ∈ T, 0 < width (V i)) :
    ∃ c : ι → Palette B k D, ∀ h, Nonempty (Layout S (T.filter fun i => c i = h) V ε F) := by
  obtain ⟨g,c,u⟩ := colors S p mk q full sub pos
  refine ⟨c,fun a => layout (f:=g a.1) (n:=a.2.2) a.2.1.isLt pack large
    (fun i m => full _ (mem_filter.mp m).1) (fun i m => sub _ (mem_filter.mp m).1) ?_⟩
  intro i m
  rw [← (mem_filter.mp m).2]
  exact u i (mem_filter.mp m).1

theorem Layout.point [Nonempty E] (l : Layout S T V ε F) (sub : ∀ i ∈ T, V i ⊆ S) :
    ∃ g : ℕ → E, ∀ i ∈ T, ∀ a, l.left i ≤ a → a ≤ l.right i →
      g a ∈ S ∧ ∃ x ∈ V i, dist (g a) x ≤ ε * width (V i) := by
  let U a := S.filter fun x => a ≤ l.rank x
  choose! g m r using fun a (h : (U a).Nonempty) => exists_min_image (U a) l.rank h
  refine ⟨g,?_⟩
  intro i y a lo hi
  obtain ⟨x,hx,e⟩ := l.endpt _ y
  have own : x ∈ U a := mem_filter.mpr ⟨sub _ y hx,hi.trans_eq e⟩
  have w := mem_filter.mp (m a ⟨x,own⟩)
  exact ⟨w.1,l.good _ y _ w.1 (lo.trans w.2) ((r a ⟨x,own⟩ x own).trans_eq e.symm)⟩

def length (F n : ℕ) := 2*(need F n+1)

theorem plenty (F n : ℕ) : 2 ≤ length F n := by unfold length; omega

/-- Keeping alternate steps makes the ordering true for all the contacts.
The test's two orders are for all pairs and for a fixed pair respectively. -/
theorem Layout.annuli [Fintype β] [Nonempty β] (l : Layout S T V ε F)
    (sub : ∀ i ∈ T, V i ⊆ S) (a : Fin (length F n) → β → ι)
    (m : ∀ j e, a j e ∈ T)
    (ord : ∀ j j', j < j' → ∀ e f, l.right (a j e) < l.right (a j' f))
    (same : ∀ j j', j < j' → ∀ e, l.right (a j e) < l.left (a j' e)) :
    ∃ O : E, ∃ d : Annuli n 200, ∀ j, ∃ t, ∀ e, ∀ x ∈ V (a t e),
      dist x O ∈ Set.Icc (d.lo j) (d.hi j) := by
  let J := Fin (need F n)
  let t (j : J) : Fin (length F n) := ⟨2*j.val,by unfold length; omega⟩
  let g (j : J) := a (t j)
  let e := Classical.arbitrary β
  have v : Intervals S l.rank univ (contacts V g) := by
    refine ⟨?_,fun i _ => biUnion_subset.mpr fun u _ => sub _ (m (t i) u),?_⟩
    · intro i _
      obtain ⟨x,h,_⟩ := l.endpt _ (m (t i) e)
      exact ⟨x,mem_contacts (V:=V) (a:=g) (e:=e) h⟩
    intro i _ j _ p x hx y hy
    obtain ⟨u,_,d⟩ := mem_biUnion.mp hx
    obtain ⟨z,_,c⟩ := mem_biUnion.mp hy
    have ij : i.val < j.val := p
    let s : Fin (length F n) := ⟨2*i.val+1,by unfold length; omega⟩
    have r := ord (t i) s (by simp [t,s]) u z
    have q := same s (t j) (by simp [t,s]; omega) z
    exact (l.inner _ (m _ _) _ d).2.trans_lt ((r.trans q).trans_le (l.inner _ (m _ _) _ c).1)
  obtain ⟨O,_,d,_,_,_,z⟩ := l.select _ v (a:=n) le_rfl
  refine ⟨O,d,fun j => ?_⟩
  obtain ⟨i,_,h⟩ := z j
  exact ⟨t i,fun u _ m => h _ (mem_contacts (a:=g) (e:=u) m)⟩

end
end Voronoi.Spots
