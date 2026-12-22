import Voronoi.Endpoint.Grid

/-!
# First and last times of cells visible from an approximate position
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}

namespace Grid

variable (g : Grid p)


def times (x : α) (t : ℕ) (z : E) :=
  (univ.filter fun i => g.center x t i = z).image (g.time x)

def tips (x : α) (t : ℕ) (z : E) : Finset ι :=
  if h : (g.times x t z).Nonempty then {(g.times x t z).min' h, (g.times x t z).max' h}
  else ∅

theorem few (x : α) (t : ℕ) (z : E) : (g.tips x t z).card ≤ 2 := by
  unfold tips
  split
  · exact (card_insert_le _ _).trans (by simp)
  · simp

theorem tip (h : g.center x t i = g.center x t j → t = 0) :
    ∃ a ∈ g.tips x t (g.center x t i), min (g.time x i) (g.time x j) ≤ a ∧
      a ≤ max (g.time x i) (g.time x j) := by
  let T := g.times x t (g.center x t i)
  have m : g.time x i ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have ne : T.Nonempty := ⟨_,m⟩
  rw [tips,dif_pos ne]
  rcases le_total (g.time x i) (g.time x j) with a|a
  · refine ⟨T.max' ne,by simp [T],(min_le_left _ _).trans (le_max' _ _ m),?_⟩
    refine le_trans ?_ (le_max_right _ _)
    by_contra! e
    obtain ⟨l,p,b⟩ := mem_image.mp (max'_mem T ne)
    have q := (mem_filter.mp p).2
    have v := h (g.between x i j l a (e.le.trans_eq b.symm) t q.symm)
    have w : l = i := g.finest.mp (v ▸ q)
    exact e.not_ge (b.ge.trans ((congrArg (g.time x) w).le.trans a))
  · refine ⟨T.min' ne,by simp [T],?_,(min'_le _ _ m).trans (le_max_left _ _)⟩
    refine le_trans (min_le_right _ _) ?_
    by_contra! e
    obtain ⟨l,p,b⟩ := mem_image.mp (min'_mem T ne)
    have v := (mem_filter.mp p).2
    have q := h (v.symm.trans (g.between x l j i (b.trans_le e.le) a t v))
    have w : l = i := g.finest.mp (q ▸ v)
    exact e.not_ge (a.trans ((congrArg (g.time x) w.symm).trans b).le)

def within (K : ℝ) (x : α) (i : ι) (t : ℕ) :=
  (univ.image (g.center x (t-1))).filter fun z =>
    dist z (p x i) ≤ (8*K+2)*g.rad (t-1)

def inspect (K : ℝ) (x : α) (i : ι) (t : ℕ) :=
  (g.within K x i t).biUnion (g.tips x (t-1))

theorem small (pack : Packing E (8*K+2) D) (x : α) (i : ι) (t : ℕ) :
    (g.inspect K x i t).card ≤ D*2*2 := by
  refine (Exponent.Storage.union_card_le _ _ (fun z _ => g.few x (t-1) z)).trans
    (Nat.mul_le_mul_right _ (g.count pack _ (p x i) (x := x) (t := t-1) ?_
      (fun z hz => (mem_filter.mp hz).2)))
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  exact ⟨j,rfl⟩

end Grid

end
end Voronoi.Endpoint
