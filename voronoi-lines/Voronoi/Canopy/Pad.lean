import Voronoi.Canopy.Net

/-!
# Padding at a prescribed integer level
-/

namespace Voronoi.Canopy

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {a b i j k l : ℤ} {D B h n m t u : ℕ} {K : ℝ}
open Anchors Log
variable {r : ℝ}

theorem scale (k : ℤ) (t : ℕ) :
    zoom (Ticks.pow16 k) t = Ticks.pow16 (k+t) := by
  rw [Ticks.add,mul_comm]
  simp [zoom,Ticks.pow16]

/-- At each level we use the same parent selection as in the
contact-set construction. The choice of color is fixed on the whole tree. -/
theorem nets (pack : Packing E 8 D) (e : S.Nonempty) (a b : ℤ) :
    ∃ F : ℕ → Net E,
      (∀ c, (F c).S = S ∧ (F c).bot < a ∧ b ≤ (F c).top) ∧
      ∀ x ∈ S, ∀ i, a ≤ i → i ≤ b →
        ∃ c < D*2+1, ∀ y ∈ S, dist y x ≤ Ticks.pow16 i/8 →
          (F c).cell x i = (F c).cell y i := by
  obtain ⟨r,p,w⟩ := spacing S
  let k := min (a-1) (Ticks.tick r)
  have l : k < a := by unfold k; omega
  have v := Ticks.pos k
  have sep : Separate S (Ticks.pow16 k) :=
    fun x m y n d => (Ticks.above p (min_le_right _ _)).trans (w _ m _ n d)
  let P (t : ℕ) := Classical.choice (parents pack (zoom_pos v (t+1)) S)
  let f := Anchors.lift _ v _ S sep P
  have h (c t) (x : E) (hx : x ∈ S) :
      dist ((f c).point (t+1) x) ((f c).point t x) ≤ (f c).scale (t+1) :=
    (P t).near c _ ((f c).sub t _ hx)
  choose m root using fun c => (f c).root
  let top (c) := max (m c) (b-k).toNat
  let G (c) : Levels S := ⟨f c,top c,fun x u y w =>
    (f c).coarser (le_max_left _ _) (root c x u y w),SpatialTree.travel (h c)⟩
  let F (c) : Net E := ⟨S,e,G c,k,scale k⟩
  have high (c) : b ≤ (F c).top := by
    change b ≤ k + (top c : ℤ)
    unfold top
    omega
  refine ⟨F,fun c => ⟨rfl,l,high c⟩,?_⟩
  intro x hx i ia ib
  let t := (i-k-1).toNat
  let c := (P t).code x
  have eq : k + ((t+1 : ℕ) : ℤ) = i := by unfold t; omega
  have idx : (F c).height i = t+1 := by
    have q := (F c).location (i:=i) ⟨by change k ≤ i; omega,ib.trans (high c)⟩
    change k + ((F c).height i : ℤ) = i at q
    omega
  have u : zoom (Ticks.pow16 k) (t+1) = Ticks.pow16 i := (scale ..).trans (congrArg _ eq)
  have close (z) (m : z ∈ S) (d : dist z x ≤ Ticks.pow16 i/8) :
      dist ((f c).point t z) x ≤ zoom (Ticks.pow16 k) (t+1)/4 := by
    have a : dist ((f c).point t z) z ≤ 2*zoom (Ticks.pow16 k) t := (f c).near t z m
    linarith only [dist_triangle ((f c).point t z) z x,a,d,u,zoom_next (Ticks.pow16 k) t]
  refine ⟨c,(P t).bound _ hx,?_⟩
  intro y hy d
  refine Node.ext rfl ?_
  rw [(F c).point hx,(F c).point hy,idx]
  exact (P t).attract x hx _ ((f c).sub t x hx) _ ((f c).sub t y hy)
    (close _ hx (by rw [dist_self]; exact div_nonneg (Ticks.pos _).le (by norm_num))) (close _ hy d)

end
end Voronoi.Canopy
