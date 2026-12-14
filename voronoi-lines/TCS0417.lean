import Voronoi.Lines
import GroupB.Continuous

/-!
# TCS-0417, near-quadratic Voronoi complexity of lines in three dimensions

Run `bash check-tcs0417.sh` from the voronoi-lines project. The script builds
the original TCS500 target and its imports on this project's Lean version.
See https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Continuous.lean#L28

The benchmark uses indexed parametric lines in a coordinate space. We turn
these into affine subspaces of Euclidean space, check the projection formula
and show that different representatives give different diagram features.
-/

namespace Atlas500.B
noncomputable section
open Classical

namespace VoronoiBridge
open Voronoi

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev pt (x : Vec 3) : E := WithLp.toLp 2 x

def site (p v : Vec 3) : AffineSubspace ℝ E :=
  AffineSubspace.mk' (pt p) (Submodule.span ℝ {pt v})

lemma site_range (p v : Vec 3) :
    (site p v : Set E) = Set.range (fun t : ℝ => pt (p + t • v)) := by
  ext x
  change x ∈ AffineSubspace.mk' _ _ ↔ _
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  change (∃ t : ℝ, t • pt v = x - pt p) ↔ _
  simp only [Set.mem_range, eq_sub_iff_add_eq, pt, WithLp.toLp_add, WithLp.toLp_smul,
    add_comm (WithLp.toLp 2 p)]

lemma dot_inner (x y : Vec 3) : dot x y = inner ℝ (pt x) (pt y) := by
  simp [dot, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma metric (x y : Vec 3) : distanceE x y = dist (pt x) (pt y) := by
  rw [distanceE, lengthE, dot_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  rfl

/-- The benchmark's projection attains the infimum over the whole line. -/
lemma distance (p v x : Vec 3) (hv : v ≠ 0) :
    Metric.infDist (pt x) (site p v : Set E) = distanceE x (projLine p v x) := by
  rw [site_range, metric]
  apply le_antisymm
  · exact Metric.infDist_le_dist_of_mem (Set.mem_range_self (dot (x-p) v / dot v v))
  apply (Metric.le_infDist (Set.range_nonempty _)).mpr
  rintro _ ⟨t, rfl⟩
  let a := dot (x-p) v / dot v v
  let r := pt x - pt (p + a • v)
  have nz : dot v v ≠ 0 := by
    rw [dot_inner, real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (mt (WithLp.toLp_eq_zero 2).mp hv))
  have orth : inner ℝ r (pt v) = 0 := by
    change inner ℝ (pt x - (pt p + a • pt v)) (pt v) = 0
    rw [← sub_sub, inner_sub_left, real_inner_smul_left, ← dot_inner,
      show pt x - pt p = pt (x-p) from rfl, ← dot_inner, div_mul_cancel₀ _ nz, sub_self]
  have split : pt x - pt (p + t • v) = r + (a - t) • pt v := by
    change pt x - (pt p + t • pt v) = pt x - (pt p + a • pt v) + (a - t) • pt v
    rw [sub_smul]
    abel
  rw [dist_eq_norm, dist_eq_norm, split]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖r‖ ^ 2 ≤ _
  rw [norm_add_sq_real, real_inner_smul_right, orth, mul_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {n : ℕ} (p v : Fin n → Vec 3)

def sites := Finset.univ.image (fun i => site (p i) (v i))

lemma nearest_iff (hv : ∀ i, v i ≠ 0) (x : Vec 3) (i : Fin n) :
    i ∈ nearestLine p v x ↔ site (p i) (v i) ∈ nearestLines (sites p v) (pt x) := by
  simp only [nearestLine, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    intro l hl
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    rw [distance _ _ _ (hv i), distance _ _ _ (hv j)]
    exact h j
  · intro h j
    rw [← distance _ _ _ (hv i), ← distance _ _ _ (hv j)]
    exact h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

def feature (x : Vec 3) : Set E :=
  connectedComponentIn {y | nearestLines (sites p v) y = nearestLines (sites p v) (pt x)} (pt x)

/-- A single feature maps continuously into a single component of the
corresponding benchmark stratum. Only this direction is needed. -/
lemma same_component (hv : ∀ i, v i ≠ 0) {x y : Vec 3}
    (h : feature p v x = feature p v y) :
    y ∈ connectedComponentIn {z | nearestLine p v z = nearestLine p v x} x := by
  let S := {z | nearestLines (sites p v) z = nearestLines (sites p v) (pt x)}
  have hx : pt x ∈ S := rfl
  have hy : pt y ∈ feature p v x := by
    rw [h]
    exact mem_connectedComponentIn (show pt y ∈ {z | nearestLines (sites p v) z =
      nearestLines (sites p v) (pt y)} from rfl)
  have cont : Continuous (WithLp.ofLp : E → Vec 3) := PiLp.continuous_ofLp _ _
  have sub : WithLp.ofLp '' S ⊆ {z | nearestLine p v z = nearestLine p v x} := by
    rintro _ ⟨z, hz, rfl⟩
    change nearestLine p v z.ofLp = nearestLine p v x
    ext i
    rw [nearest_iff p v hv, nearest_iff p v hv]
    exact iff_of_eq (congrArg (fun s => site (p i) (v i) ∈ s)
      (show nearestLines (sites p v) z = nearestLines (sites p v) (pt x) from hz))
  exact connectedComponentIn_mono x sub (cont.mapsTo_connectedComponentIn hx hy)

end VoronoiBridge

open VoronoiBridge Voronoi

/-- Inject the disjoint union of the benchmark representatives into the
diagram. Distinctness of lines, the bound on tie size and smoothness are unused. -/
theorem tcs0417_yes : tcs0417 := by
  intro ε hε
  obtain ⟨C, hC, bound⟩ := line_voronoi_upper hε
  refine ⟨C, hC, ?_⟩
  intro n hn p v hv _ _ _ counts h
  have card : (sites p v).card ≤ n := by
    unfold sites
    exact Finset.card_image_le.trans (by simp)
  have ne : (sites p v).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))⟩
  have dim : ∀ l ∈ sites p v, Module.finrank ℝ l.direction = 1 := by
    intro l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    rw [site, AffineSubspace.direction_mk']
    exact finrank_span_singleton (mt (WithLp.toLp_eq_zero 2).mp (hv i))
  obtain ⟨finite, upper⟩ := bound _ ne dim
  apply le_trans _ (upper.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast card) (by positivity)) hC.le))
  choose reps label sep using h
  let f : (Σ I, Fin (counts I)) → Set E := fun a => feature p v (reps a.1 a.2)
  have mem : ∀ a ∈ Set.univ, f a ∈ lineDiagram (sites p v) :=
    fun a _ => ⟨pt (reps a.1 a.2), rfl⟩
  have unique : Set.InjOn f Set.univ := by
    rintro ⟨I, i⟩ _ ⟨J, j⟩ _ eq
    have same := same_component p v hv (x := reps I i) (y := reps J j) eq
    rw [label I i] at same
    have e : nearestLine p v (reps J j) = I :=
      connectedComponentIn_subset {z | nearestLine p v z = I} (reps I i) same
    rw [label J j] at e
    subst J
    have ij : i = j := by_contra fun ne => sep I i j ne same
    rw [ij]
  have le := Set.ncard_le_ncard_of_injOn f mem unique finite
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_fin] at le
  exact_mod_cast le

#print axioms Atlas500.B.tcs0417_yes

end
end Atlas500.B
