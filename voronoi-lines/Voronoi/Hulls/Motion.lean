import Voronoi.Hulls.Region

/-!
# The outer graph bound from separated blocks of contact positions
-/

namespace Voronoi.Hulls

open Finset Exponent Exponent.Count Nearest Budget Orders Short Anchors
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {ι β : Type} [Fintype ι] [LinearOrder ι]
variable {A : Finset R3} {f : Grid A} {w : R3 → ℕ} {g : ι → Finset S.label} {a : ι → ι}
variable {p : ι → R3} {t u : ι} {b D C K L n m : ℕ} {X Y Z : R3}

variable (v : Positions S w g a p)
variable {E : Finset (S.label × S.label)} {r : Fin b → E → ι}

namespace Positions
include v
omit [Fintype ι]

theorem rows (tiles : Tiles f S.M (feet S) S.d) [Nonempty ↥E]
    (l : ∀ i j, i < j → ∀ e d, r i e < a (r j d)) :
    let V := contacts (feet S) (fun i e => g (r i e))
    Rows f w univ V V 0 := by
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  let V := contacts (feet S) (fun i e => g (r i e))
  let e := Classical.arbitrary ↥E
  have inside (i) (_ : i ∈ (univ : Finset (Fin b))) : V i ⊆ A :=
    biUnion_subset.mpr fun _ _ => tiles.sub _ (v.mem _)
  have full (i) (_ : i ∈ (univ : Finset (Fin b))) : (V i).Nonempty :=
    ⟨_,mem_contacts (e:=e) (v.last (r i e))⟩
  refine ⟨⟨full,inside,?_⟩,full,inside,?_,?_⟩
  · intro i _ j _ h x hx y hy
    obtain ⟨d,_,m⟩ := mem_biUnion.mp hx
    obtain ⟨u,_,n⟩ := mem_biUnion.mp hy
    exact v.ordered_feet (l _ _ h d u) m n
  · intro z
    apply card_le_one.mpr
    intro i hi _ _
    have c := (mem_filter.mp hi).2
    exfalso
    obtain ⟨x,hx,y,hy,d⟩ := (S.s.mark _ (v.mem (r i e))).attained
    have q : S.Q (g (r i e)) x = S.Q (g (r i e)) y := by
      simpa only [f.first] using
        (c _ (mem_contacts (k:=i) (e:=e) (mem_feet (S:=S) hx))).trans
          (c _ (mem_contacts (k:=i) (e:=e) (mem_feet (S:=S) hy))).symm
    change dist (S.Q _ x) (S.Q _ y) = S.d (g (r i e)) at d
    rw [q,dist_self] at d
    exact (S.positive_d _ (v.mem _)).ne d
  intro t z
  apply nonpos_iff_eq_zero.mpr
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨x,m,h⟩ := (mem_filter.mp hi).2
  exact h _ m Iff.rfl

theorem outer (V : Motion χ) (pack : Spatial.Packing R3 (64*200+2) D)
    (tiles : Tiles f S.M (feet S) S.d) (rank : Ranks f 0 w) :
    Spans.Outer g a (amount 0 D V.need) (density (V.price V.need (levels S.n))) := by
  intro E r m l
  rcases E.eq_empty_or_nonempty with rfl|ne
  · intro z; simp
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr ne
  have h := v.rows tiles l
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  have small := (Spatial.monotone (show
    univ.biUnion (contacts (feet S) (fun i e => g (r i e))) ⊆ A from
    biUnion_subset.mpr h.inside)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨O,_,u,_,_,_,steps⟩ := annuli (k:=V.need) rank h (by norm_num : (0:ℝ) < 200) pack
    (by simp) (add_pos_of_nonneg_of_pos (Spatial.nonneg A) one_pos) small
  let T := S.inUnits O one_pos
  let F (x y : S.label) := (x,y) ∈ E
  refine cheap (V.cover (levels S.n) (S:=T) (F:=F) (a:=u.lo) (z:=u.hi) le_rfl
    (fun t => (u.lo_pos t).le) u.valid ?_ ?_) S.rank_size (fun _ q => q)
  · intro i j lt
    linarith only [u.lo_pos i,u.valid i,u.gaps lt]
  intro x y he t
  obtain ⟨j,_,s⟩ := steps t
  let e : E := ⟨(x,y),he⟩
  have hit := Sample.hit (S:=S) (mem_occurrences.mpr ⟨v.mem _,m j e⟩)
  refine ⟨g (r j e),⟨hit.mem,hit.left,hit.right,hit.ne⟩,?_⟩
  intro z hz
  rw [Set.mem_Icc,Sample.shift]
  exact s _ (mem_contacts (k:=j) (e:=e) (mem_feet (S:=S) (hit.mem_of hz)))

end Positions

end
end Voronoi.Hulls
