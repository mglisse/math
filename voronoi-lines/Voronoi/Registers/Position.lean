import Voronoi.Registers.Rate
import Voronoi.Endpoint.Unique

/-!
# Encoding additional names by widely separated real numbers
-/

namespace Voronoi.Registers

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {α β ι : Type} {z : α → α → β} {H F : Finset (Tag α ι × Tag α ι)}
variable {E : Finset (α × α)} {L C D h b m n q k d : ℕ}

open Log.Cut.Overlap

variable {U : Type} [MetricSpace U] {p : α → ι → U} {v : α → ι → β}
variable {A : α × α → Finset ι} {K : ℝ} {a : Bool} {e : α × α} {i j : ι}
variable {g : α → ι → ℝ}

/-- The extra name at either end of a pair is independent of its time. -/
def Keeps (v : α → ι → β) (z : α → α → β) (A : α × α → Finset ι) :=
  ∀ ⦃e i⦄, i ∈ A e → ∀ a, v (side a e) i = z (side a e) (side (!a) e)

/-- Whenever names differ, the new coordinate determines the distance. -/
structure Far (p : α → ι → U) (v : α → ι → β) (g : α → ι → ℝ) : Prop where
  same : ∀ ⦃x i j⦄, v x i = v x j → g x i = g x j
  large : ∀ ⦃x i j⦄, v x i ≠ v x j → dist (p x i) (p x j) ≤ dist (g x i) (g x j)

theorem separate [Fintype α] [Fintype ι] (p : α → ι → U) (v : α → ι → β) :
    ∃ g, Far p v g := by
  let W := (univ : Finset (α × ι)).image (Function.uncurry p)
  let r := Spatial.width W
  let h := Function.uncurry v
  let f := Fintype.equivFin ↥(Set.range h)
  let t : α → ι → ℕ := fun x i => (f (Set.rangeFactorization h (x,i))).val
  have sound (x i j) : t x i = t x j ↔ v x i = v x j := by
    refine ⟨fun u => congrArg Subtype.val (f.injective (Fin.ext u)),fun u => ?_⟩
    exact congrArg (fun y => (f y).val) (Subtype.ext u)
  have size (x i) : p x i ∈ W := mem_image.mpr ⟨(x,i),mem_univ _,rfl⟩
  have pos : 0 ≤ r := Spatial.nonneg W
  refine ⟨fun x i => r*(t x i : ℝ),?_,?_⟩
  · intro x i j a
    dsimp only
    rw [(sound x i j).mpr a]
  intro x i j a
  refine (Spatial.dist_le (size x i) (size x j)).trans ?_
  change r ≤ dist (r*(t x i:ℝ)) (r*(t x j:ℝ))
  rw [Real.dist_eq,le_abs]
  rcases lt_or_gt_of_ne (mt (sound x i j).mp a) with u|u
  · have l : (t x i:ℝ)+1 ≤ t x j := by exact_mod_cast u
    exact .inr (by linarith only [mul_le_mul_of_nonneg_left l pos])
  have l : (t x j:ℝ)+1 ≤ t x i := by exact_mod_cast u
  exact .inl (by linarith only [mul_le_mul_of_nonneg_left l pos])

def point (p : α → ι → U) (g : α → ι → ℝ) (x : α) (i : ι) := (p x i,g x i)

theorem equal (h : Far p v g) (f : Keeps v z A) (a : Bool) (u : i ∈ A e) (w : j ∈ A e) :
    dist (point p g (side a e) i) (point p g (side a e) j) =
      dist (p (side a e) i) (p (side a e) j) := by
  rw [point,point,Prod.dist_eq,h.same ((f u a).trans (f w a).symm),dist_self,
    max_eq_left dist_nonneg]

omit [MetricSpace U] in
theorem injective (g : α → ι → ℝ) (w : PairUnique p A) : PairUnique (point p g) A :=
  fun _ _ _ a b k e => w a b k (congrArg Prod.fst e)

theorem compare (h : Far p v g) (f : Keeps v z A) (w : Comparable p A K) :
    Comparable (point p g) A K := by
  intro x y i j u b
  have t {x y i} (a : i ∈ A (x,y) ∨ i ∈ A (y,x)) : v x i = z x y :=
    a.elim (fun d => f d false) (fun d => f d true)
  have d {x y} (l : i ∈ A (x,y) ∨ i ∈ A (y,x)) (r : j ∈ A (x,y) ∨ j ∈ A (y,x)) :
      dist (point p g x i) (point p g x j) = dist (p x i) (p x j) := by
    rw [point,point,Prod.dist_eq,h.same ((t l).trans (t r).symm),dist_self,
      max_eq_left dist_nonneg]
  rw [d u b,d u.symm b.symm]
  exact w x y i j u b

end
end Voronoi.Registers
