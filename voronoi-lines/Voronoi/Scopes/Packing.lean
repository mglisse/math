import Voronoi.Scopes.Cells

/-!
# The number of possible cells for a long pair
-/

namespace Voronoi.Scopes

open Finset Exponent Exponent.Nearest Precision
open scoped Classical
noncomputable section

variable {ι : Type} {m n K : ℕ} {x y : ℝ} {a b : ℤ}
open Exponent.Spatial Anchors
variable {E : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {X : ι → E} {ρ R : ι → ℝ} {i j : ι} {A : Finset ι} {D : ℕ}

structure Together (K m : ℕ) (X : ι → E) (ρ R : ι → ℝ) (i j : ι) : Prop where
  width : ρ i ≤ ceiling m^K*ρ j
  radius : R i ≤ ceiling m^K*R j
  position : dist (X i) (X j) ≤ ceiling m^K*ρ j

variable [DecidableEq E]

theorem price_point (f : Grid S) (pack : Packing E 3 D) (x : ∀ i ∈ A, X i ∈ S)
    (h : ∀ i ∈ A, ∀ j ∈ A, dist (X i) (X j) ≤ f.scale m) :
    (A.image (fun i => f.point m (X i))).card ≤ D*2 := by
  rcases A.eq_empty_or_nonempty with l|l
  · simp [l]
  obtain ⟨j,hj⟩ := l
  let T := A.image (fun i => f.point m (X i))
  have g : Separate T (f.scale m) := by
    intro w hw z hz e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact f.apart m _ (x i hi) _ (x k hk) e
  apply g.local_count pack (f.pos m) (X j) Subset.rfl
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  linarith only [h i hi j hj,f.near m _ (x i hi),
    dist_triangle (f.point m (X i)) (X i) (X j)]

def price (K D : ℕ) := (K+1)*(K+1)*(D*2)

theorem price_cell (f : Grid S) (pack : Packing E 3 D) (x : ∀ i ∈ A, X i ∈ S)
    (p : ∀ i ∈ A, 0 < ρ i) (r : ∀ i ∈ A, 0 < R i)
    (h : ∀ i ∈ A, ∀ j ∈ A, Together K m X ρ R i j) :
    (A.image (cell f K X ρ R m)).card ≤ price K D := by
  let w := fun i => (bin m (ρ i),bin m (R i))
  have sub : A.image w ⊆ (A.image fun i => bin m (ρ i)) ×ˢ (A.image fun i => bin m (R i)) :=
    image_subset_iff.mpr fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
  have b := (card_le_card sub).trans (card_product ..).le
  have v := b.trans (Nat.mul_le_mul (price_bin p (fun i a j c => (h i a j c).width))
    (price_bin r (fun i a j c => (h i a j c).radius)))
  refine refine_count ?_ v
  intro t
  let B := A.filter fun i => w i = t
  rcases B.eq_empty_or_nonempty with l|l
  · change (B.image _).card ≤ _; simp [l]
  obtain ⟨j,hj⟩ := l
  let n := level f K m (ρ j)
  have g (i) (hi : i ∈ B) : level f K m (ρ i) = n :=
    level_same f K (congrArg Prod.fst ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have u : B ⊆ A := filter_subset _ _
  refine (transfer (A:=B) (f:=fun i => f.point n (X i)) ?_).trans
    (price_point f pack (fun i hi => x i (u hi)) ?_)
  · intro i hi k hk d
    exact same_cell.mpr ⟨congrArg Prod.fst ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm),
      congrArg Prod.snd ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm),by rwa [g i hi]⟩
  intro i hi k hk
  exact (h i (u hi) k (u hk)).position.trans ((low f K m _).trans_eq (congrArg f.scale (g k hk)))

end
end Voronoi.Scopes
