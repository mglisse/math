import Voronoi.Anchors.Rows
import Voronoi.Short.All

/-!
# From spatial cells to a test on moving contacts
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c δ M ε s : ℝ} {N : R3}
variable {A : Finset R3} {f : Grid A} {g : Finset S.label → R3}

def feet (S : Sample R3 χ) (i : Finset S.label) := i.image (S.Q i)

theorem mem_feet (h : x ∈ i) : S.Q i x ∈ feet S i := mem_image_of_mem _ h

theorem exact_width (m : i ∈ S.M) : Spatial.width (feet S i) = S.d i := by
  apply le_antisymm (Spatial.width_le (S.positive_d i m).le ?_)
  · obtain ⟨x,hx,y,hy,e⟩ := (S.s.mark _ m).attained
    change dist (S.Q i x) (S.Q i y) = S.d i at e
    rw [← e]
    exact Spatial.dist_le (mem_image_of_mem (S.Q i) hx) (mem_image_of_mem (S.Q i) hy)
  intro x hx y hy
  obtain ⟨a,u,rfl⟩ := mem_image.mp hx
  obtain ⟨b,v,rfl⟩ := mem_image.mp hy
  exact (S.s.mark _ m).spread _ u _ v

def Packed (S : Sample R3 χ) :=
  ∃ (A : Finset R3) (f : Grid A) (g : Finset S.label → R3), Tiles f S.M (feet S) S.d ∧ Layer f S.M (feet S) S.d g

def Root (S : Sample R3 χ) := Ball S.M (feet S) S.d

theorem limit (V : Motion χ) (pack : Spatial.Packing R3 (64*200+2) D)
    (tiles : Tiles f S.M (feet S) S.d) (layer : Layer f S.M (feet S) S.d g)
    {w : R3 → ℕ} (rank : Ranks f 0 w) :
    Timeline.Limit univ (Timeline.contract (w ∘ g) (occurrences S.M))
      (amount 1 D V.need) (density (V.price V.need (levels S.n))) := by
  rintro E _ ⟨r,m,p⟩
  rcases E.eq_empty_or_nonempty with rfl|ne
  · intro l; simp
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr ne
  choose i mi xi using fun t e => mem_image.mp (m t e)
  have inside (t) (e : E) : i t e ∈ S.M := (mem_occurrences.mp (mi t e)).1
  have v := anchors (a:=i) (w:=w) layer tiles (fun j hj => by
    rw [exact_width hj]; exact S.positive_d j hj) inside
    (fun t u lt e c => (xi t e).trans_lt ((p _ _ lt e c).trans_eq (xi _ _).symm))
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  have small := (Spatial.monotone (show univ.biUnion (contacts (feet S) i) ⊆ A from
    biUnion_subset.mpr v.inside)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨O,_,a,_,_,_,steps⟩ := annuli (k:=V.need) rank v (by norm_num : (0:ℝ) < 200) pack
    (by simp) (add_pos_of_nonneg_of_pos (Spatial.nonneg A) one_pos) small
  let T := S.inUnits O one_pos
  let F (x y : S.label) := (x,y) ∈ E
  refine cheap (V.cover (levels S.n) (S:=T) (F:=F) (a:=a.lo) (z:=a.hi) le_rfl
    (fun t => (a.lo_pos t).le) a.valid ?_ ?_) S.rank_size (fun e he => he)
  · intro t u lt
    linarith only [a.lo_pos t,a.valid t,a.gaps lt]
  intro x y he t
  obtain ⟨u,_,s⟩ := steps t
  let e : E := ⟨(x,y),he⟩
  have hit := Sample.hit (S:=S) (mi u e)
  refine ⟨i u e,⟨hit.mem,hit.left,hit.right,hit.ne⟩,?_⟩
  intro z hz
  rw [Set.mem_Icc,Sample.shift]
  exact s _ (mem_contacts (k:=u) (e:=e) (mem_feet (S:=S) (hit.mem_of hz)))

theorem on_layer (V : Motion χ) (next : Feasible (χ:=χ) 0 (fun _ => Root)) :
    Feasible (χ:=χ) 0 (fun _ => Packed) := by
  obtain ⟨D,s⟩ := Spatial.packing R3 (64*200+2)
  refine next.step (amount 1 D V.need) (V.slow V.need).density ?_
  rintro q S e ⟨A,f,g,tiles,layer⟩
  obtain ⟨w,rank⟩ := order f
  subst q
  refine ⟨ℕ,inferInstance,w ∘ g,limit V s tiles layer rank,?_⟩
  intro i hi
  apply represents
  obtain ⟨z,s,p,cover⟩ := layer.ball i hi
  refine ⟨z,s,p,?_⟩
  intro j hj
  obtain ⟨m,a⟩ := mem_fiber.mp hj
  have inside (k) (hk : k ∈ S.M) : g k ∈ (↑A : Set R3) := by
    obtain ⟨u,hu,v⟩ := layer.rep _ hk
    exact tiles.sub _ hu v
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  exact cover _ (mem_filter.mpr ⟨m,rank.inj (inside _ m) (inside _ hi) a⟩)

end
end Voronoi.Anchors
