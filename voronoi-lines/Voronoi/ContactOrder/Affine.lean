import Voronoi.ContactPoints
import Voronoi.ContactOrder.Count

/-!
# Expressing the radius hypothesis with Mathlib lines and metric distance
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {α : Type} {L : Finset (AffineSubspace ℝ R3)} {A : ↥L → Site R3} {k : ℕ} {R : ℝ}

open Lines

theorem parallel_units {a b : Site R3} (p : a.u = b.u ∨ a.u = -b.u) :
    (affine a).Parallel (affine b) := by
  apply AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr
  constructor
  · rw [affine,affine,AffineSubspace.direction_mk',AffineSubspace.direction_mk']
    rcases p with eq|eq
    · rw [eq]
    rw [eq]
    ext x
    rw [Submodule.mem_span_singleton,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨-t,by rw [neg_smul,smul_neg]⟩
    · rintro ⟨t,rfl⟩; exact ⟨-t,by rw [neg_smul,smul_neg,neg_neg]⟩
  have ne (s : Site R3) : affine s ≠ ⊥ := by
    intro e
    have d := dimension s
    rw [e,AffineSubspace.direction_bot,finrank_bot] at d
    exact zero_ne_one d
  simp [ne]

theorem angle {a b : Site R3} (p : ¬(affine a).Parallel (affine b)) :
    -1 < inner ℝ a.u b.u ∧ inner ℝ a.u b.u < 1 := by
  have n : a.u ≠ b.u := fun h => p (parallel_units (.inl h))
  have m : a.u ≠ -b.u := fun h => p (parallel_units (.inr h))
  have x := sq_pos_of_pos (norm_sub_pos_iff.mpr n)
  have y := sq_pos_of_pos (norm_sub_pos_iff.mpr m)
  rw [norm_sub_sq_real,a.unit,b.unit] at x
  rw [sub_neg_eq_add,norm_add_sq_real,a.unit,b.unit] at y
  constructor <;> linarith only [x,y]

variable (h : ∀ i : L, Set.range (A i).atStation = (i.val : Set R3))
include h

theorem skew (p : (L : Set (AffineSubspace ℝ R3)).Pairwise
    (fun i j => Disjoint (i : Set R3) (j : Set R3) ∧ ¬i.Parallel j)) : Skew A := by
  have eq (i : L) : affine (A i) = i.val :=
    SetLike.coe_injective ((affine_range _).symm.trans (h i))
  constructor
  · intro i j n t s e
    have x : (A i).atStation t ∈ (i.val : Set R3) := by rw [← h i]; exact Set.mem_range_self _
    have y : (A j).atStation s ∈ (j.val : Set R3) := by rw [← h j]; exact Set.mem_range_self _
    rw [e] at x
    exact Set.disjoint_left.mp (p i.property j.property (fun e => n (Subtype.ext e))).1 x y
  · intro i j n
    apply angle
    rw [eq,eq]
    exact (p i.property j.property (fun e => n (Subtype.ext e))).2

theorem radius (sk : Skew A) (m : Finset ↥L) (l : m.card = k+2) (X : R3)
    (win : ∀ i : L, i ∈ m ↔ i.val ∈ nearestLines L X)
    (d : ∀ i ∈ m, Metric.infDist X (i.val : Set R3) ∈ Set.Icc R (2*R)) :
    InRange A k R m := by
  have t : Leads none A m X := fun i =>
    (win i).trans ((nearest_iff h i).trans (exact_winners A X i))
  obtain ⟨r,s,w⟩ := t.mark (fun _ _ _ _ n => sk.feet n X) (by omega)
  obtain ⟨i,p⟩ := card_pos.mp (by omega : 0 < m.card)
  refine ⟨l,X,r,s,w,?_⟩
  have v := d i p
  rwa [Lines.distance (h i),w.radius _ p] at v

end
end Voronoi.ContactOrder
