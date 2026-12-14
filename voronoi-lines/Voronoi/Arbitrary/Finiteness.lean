import Voronoi.Arbitrary.Cell

/-!
# Finiteness and relative openness for arbitrary inputs
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open RealAlgebra RealAlgebra.Context

variable [Fintype α]

theorem exact_formula {A R W : Type*} [CommRing R] {D : Context A W R}
    {X : A → W → R3} (p : D.vector X) (L : A → α → Site R3) (T : A → Finset α) :
    D.formula (fun a z => Exact (L a) (T a) (X a z)) := by
  unfold Exact
  apply formula.all
  intro i
  have b := D.fixed (fun a => i ∈ T a)
  have f : D.formula (fun a w => ∀ j, (L a j).score (X a w) ≤ (L a i).score (X a w)) :=
    formula.all fun j => (p.score (fun a => L a j)).le (p.score (fun a => L a i))
  refine ((b.imp f).and (f.imp b)).congr ?_
  exact fun _ _ => iff_iff_implies_and_implies.symm

theorem finite_cells (L : α → Site R3) : Finite (Cell L) := by
  obtain ⟨m,_,g⟩ := space_bound (A:=Finset α) (P:=fun S x => x ∈ region L S)
    (exact_formula (xyz_poly (Finset α)) (fun _ => L) id)
  choose tag k using g
  apply Finite.of_injective (fun C : Cell L => (C.labels,tag C.labels C.rep))
  intro C D e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  rw [← a] at b
  exact Cell.common (C.joined C.inside (k _ _ _ C.win b)) D.inside

noncomputable instance cells (L : α → Site R3) : Fintype (Cell L) := by
  haveI := finite_cells L
  exact Fintype.ofFinite _

theorem finite_features (L : α → Site R3) : (features L).Finite :=
  Set.finite_coe_iff.mp (finite_cells L)

theorem card_features (L : α → Site R3) :
    (features L).ncard = Fintype.card (Cell L) :=
  (Nat.card_coe_set_eq _).symm.trans Nat.card_eq_fintype_card

namespace Cell

variable (C : Cell L)

theorem relative_open (h : x ∈ C.part) : ∀ᶠ y in 𝓝 x, Exact L C.labels y → y ∈ C.part := by
  have d : ∀ᶠ y in 𝓝 x, ∀ D : Cell L, C.labels = D.labels → y ∈ D.part → C = D := by
    refine eventually_all.mpr ?_
    intro D
    by_cases b : x ∈ closure D.part
    · exact Eventually.of_forall fun _ e _ => common h (D.closed b (e ▸ C.exact_at h))
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds b] with y hy _ g
      exact False.elim (hy (subset_closure g))
  filter_upwards [d] with y f w
  have m : y ∈ (of_win w).part := w.mem
  exact (congrArg Cell.part (f (of_win w) rfl m)).symm ▸ m

omit [Fintype α] in
/-- A component against an ambient connected set. Its incidence
propagates if closure membership is relatively open there. -/
theorem propagate {W : Set R3} (pre : IsPreconnected W) (h : x ∈ closure C.part)
    (hx : x ∈ W) (hy : y ∈ W)
    (openC : ∀ z ∈ W, z ∈ closure C.part →
      ∀ᶠ r in 𝓝 z, r ∈ W → r ∈ closure C.part) : y ∈ closure C.part := by
  let A := closure C.part
  have step (z) (hz : z ∈ W) : ∀ᶠ t in 𝓝[W] z, (z ∈ A ↔ t ∈ A) := by
    by_cases b : z ∈ A
    · exact (eventually_nhdsWithin_iff.mpr (openC z hz b)).mono
        fun _ m => iff_of_true b m
    · have cl : IsClosed A := isClosed_closure
      filter_upwards [mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds b)] with u h
      exact iff_of_false b h
  exact (pre.induction₂ (fun z t => z ∈ A ↔ t ∈ A) step
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp h

omit [Fintype α] in
theorem propagate_path {W : Set R3} (j : JoinedIn W x y) (h : x ∈ closure C.part)
    (openC : ∀ z ∈ W, z ∈ closure C.part →
      ∀ᶠ r in 𝓝 z, r ∈ W → r ∈ closure C.part) : y ∈ closure C.part := by
  have sub : Set.range j.somePath ⊆ W := by
    rintro _ ⟨t,rfl⟩
    exact j.somePath_mem t
  exact C.propagate (isPreconnected_range j.somePath.continuous) h
    ⟨0,j.somePath.source⟩ ⟨1,j.somePath.target⟩
    (fun z hz d => (openC z (sub hz) d).mono fun _ e a => e (sub a))

end Cell

end Voronoi.Arbitrary
