import Voronoi.Spots.Insert

/-!
# Annuli for orders with extra cells
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {x y z : E} {v u t k s D a : ℕ} {K R ε : ℝ} {w : E → ℕ}
variable {b : ℕ → E → Bool} {V : ι → Finset E} {T U : Finset ι}

theorem count_image {X Y Z : Type} [Nonempty X] {W : Finset X} {p : X → Y} {q : X → Z}
    (h : ∀ x ∈ W, ∀ y ∈ W, p x = p y → q x = q y) :
    (W.image q).card ≤ (W.image p).card := by
  refine card_le_card_of_injOn (fun z => p (Function.invFunOn q (↑W : Set X) z)) ?_ ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (Function.invFunOn_mem (f:=q) (s:=(↑W : Set X))
      ⟨x,hx,rfl⟩)
  intro x hx y hy d
  have a : ∃ u ∈ (↑W : Set X), q u = x := mem_image.mp hx
  have b : ∃ u ∈ (↑W : Set X), q u = y := mem_image.mp hy
  exact (Function.invFunOn_eq a).symm.trans
    ((h _ (Function.invFunOn_mem a) _ (Function.invFunOn_mem b) d).trans (Function.invFunOn_eq b))

theorem grid_count (f : Grid S) (pack : Packing E (K+2) D) (t : ℕ) (y : E)
    {U : Finset E} (s : U ⊆ S) (l : ∀ x ∈ U, dist x y ≤ K*f.scale t) :
    (U.image (f.point t)).card ≤ D*2 := by
  have sep : Separate (S.image (f.point t)) (f.scale t) := by
    intro x hx z hz d
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact f.apart t _ hu _ hv d
  refine sep.local_count pack (f.pos _) y (image_mono _ s) ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  linarith only [dist_triangle (f.point t x) x y,l x hx,f.near t x (s hx)]

variable [LinearOrder ι] {small : s < k} {n : ℕ}

theorem distant (h : Compatible (parts f small b) 0 w) (v : Intervals S w T V)
    (pack : Packing E (K*(4*16^k)+2) D)
    (sm : ∀ z, (entire (parts f small b) T V t z).card < a)
    (big : D*2*(a+2) < T.card) (y : E) :
    ∃ i ∈ T, ∀ x ∈ V i, K*(4*16^k*f.scale (layer k s (t/2))) ≤ dist x y := by
  letI : DecidableEq (E × Bool) := Classical.typeDecidableEq _
  let l := layer k s (t/2)
  let A := S.filter fun x => dist x y < K*(4*16^k*f.scale l)
  have pay : (A.image (f.point l)).card ≤ D*2 := by
    apply grid_count f pack _ _ (filter_subset _ _)
    intro x m
    rw [mul_assoc]
    exact (mem_filter.mp m).2.le
  letI : Nonempty E := ⟨y⟩
  have q : (A.image ((parts f small b).point t)).card ≤ D*2 :=
    (count_image (fun _ _ _ _ e => finer (b:=b) small e)).trans pay
  obtain ⟨i,hi,u⟩ := Orders.Space.outside h v sm big A q
  exact ⟨i,hi,fun x m => le_of_not_gt fun g =>
    u x m (mem_filter.mpr ⟨v.inside _ hi m,g⟩)⟩

theorem select (h : Compatible (parts f small b) 0 w) (v : Intervals S w T V)
    (p : 0 < K) (pack : Packing E (K*(4*16^k)+2) D)
    (l : need D n ≤ T.card) (pos : 0 < R) (size : width (T.biUnion V) ≤ R) :
    Selected T V n K R := by
  letI : DecidableEq (E × Bool) := Classical.typeDecidableEq _
  induction n generalizing R T with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card from l)
    obtain ⟨y,m⟩ := v.full i hi
    have my : y ∈ T.biUnion V := mem_biUnion.mpr ⟨i,hi,m⟩
    let d : Annuli 0 K :=
      ⟨R,Fin.elim0,Fin.elim0,pos,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
        fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    exact ⟨y,my,d,le_rfl,fun j => Fin.elim0 j,⟨i,hi,fun _ e =>
      (dist_le (mem_biUnion.mpr ⟨i,hi,e⟩) my).trans size⟩,fun j => Fin.elim0 j⟩
  | succ n ih =>
    let m := need D n + 2
    change m + D*2*(m+2) ≤ _ at l
    have pm : 1 < m := by unfold m; omega
    obtain ⟨t,z,many,sm⟩ := scale_exists (parts f small b) v pm (by omega)
    let U := entire (parts f small b) T V (t+1) z
    have sub : U ⊆ T := filter_subset _ _
    let B := 4*16^k*f.scale (layer k s (t/2))
    have pb : 0 < B := mul_pos (by positivity) (f.pos _)
    have cap : width (U.biUnion V) ≤ min R B := by
      refine le_min ((monotone (biUnion_subset_biUnion_of_subset_left _ sub)).trans size)
        (width_le pb.le ?_)
      intro x hx y hy
      obtain ⟨i,hi,a⟩ := mem_biUnion.mp hx
      obtain ⟨j,hj,c⟩ := mem_biUnion.mp hy
      exact span (b:=b) (t:=t) small (v.inside _ (sub hi) a) (v.inside _ (sub hj) c)
        (((mem_filter.mp hi).2 _ a).trans ((mem_filter.mp hj).2 _ c).symm)
    have inner := ih (v.sub sub) ((Nat.le_add_right _ _).trans many) (lt_min pos pb) cap
    refine Orders.Space.append p inner sub (min_le_left _ _) v.full size (fun y => ?_)
    obtain ⟨i,hi,g⟩ := distant h v pack sm (by omega) y
    exact ⟨i,hi,fun x hx =>
      (mul_le_mul_of_nonneg_left (min_le_right _ _) p.le).trans (g x hx)⟩

end
end Voronoi.Spots
