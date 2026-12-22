import Voronoi.Incidence.Definition
import Voronoi.Incidence.Add

/-!
# Translating the two counts to the affine-line diagram
-/

namespace Voronoi.Lines

open Arbitrary Exponent Exponent.Nearest Finset
open scoped Classical

variable {L : Finset (AffineSubspace ℝ R3)} {F : ↥L → Site R3} {d G : ℕ}
variable (g : ∀ i : L, Set.range (F i).atStation = (i.val : Set R3))

theorem range_iff (s : Site R3) (x : R3) :
    x ∈ Set.range s.atStation ↔ ‖x‖^2 - 2*s.score x = 0 := by
  rw [← s.distance,sq_eq_zero_iff,norm_eq_zero,Site.residual,sub_eq_zero]
  constructor
  · rintro ⟨t,rfl⟩
    rw [Site.foot,s.station_at]
  · exact fun h => ⟨_,h.symm⟩

include g in
theorem distinct : Distinct F := by
  apply distinct_of_injective
  intro i j h
  change (F i).score = (F j).score at h
  apply Subtype.ext
  apply SetLike.coe_injective
  rw [← g,← g]
  ext x
  rw [range_iff,range_iff,h]

include g in
theorem from_diagram {D : Set R3} (h : D ∈ lineDiagram L) : ∃ C : Cell F, C.part = D := by
  rw [diagram_eq g] at h
  obtain ⟨x,b,e⟩ := h
  exact ⟨⟨x,b⟩,e⟩

theorem cover {α β : Type} {S : Set β} {A : Finset α} {n : ℕ} (f : α → β)
    (b : A.card ≤ n) (h : S ⊆ f '' (A : Set α)) : S.Finite ∧ S.ncard ≤ n := by
  have p := A.finite_toSet.image f
  refine ⟨p.subset h,((Set.ncard_le_ncard h p).trans (Set.ncard_image_le A.finite_toSet)).trans ?_⟩
  rwa [Set.ncard_coe_finset]

variable [Nonempty ↥L] (c : Allowance F d G)

variable {Y : ℕ} (pay : Payment F d G Y)

include g c pay in
theorem memberships : (lineMemberships L).Finite ∧
    (lineMemberships L).ncard ≤ d^14 * Y := by
  let A := Finset.univ.sigma fun C : Cell F => C.labels
  have b : A.card ≤ d^14 * Y := by
    unfold A
    rw [card_sigma]
    exact weight_total c (distinct g) pay
  apply cover (fun a : Entry F => (a.fst.part,a.snd.val)) b
  rintro ⟨D,i⟩ ⟨m,x,h,p⟩
  change i ∈ nearestLines L x at p
  obtain ⟨C,e⟩ := from_diagram g m
  let j : L := ⟨i,p.1⟩
  have u : j ∈ winners F x := (nearest_iff g j).mp p
  rw [winners_eq (C.exact_at (show x ∈ C.part by rw [e]; exact h))] at u
  exact ⟨⟨C,j⟩,mem_sigma.mpr ⟨mem_univ _,u⟩,Prod.ext e rfl⟩

include g c pay in
theorem incidences : (lineIncidences L).Finite ∧
    (lineIncidences L).ncard ≤ d^24 * Y := by
  let A := Finset.univ.filter fun a : Cell F × Cell F => a.1.Touch a.2
  have b := Cell.touch_count c (distinct g) pay (A:=A) fun _ m => (mem_filter.mp m).2
  apply cover (fun a : Cell F × Cell F => (a.1.part,a.2.part)) b
  rintro ⟨D,E⟩ ⟨m,n,x,h,p⟩
  obtain ⟨C,e⟩ := from_diagram g m
  obtain ⟨B,r⟩ := from_diagram g n
  have t : C.Touch B := ⟨x,by rw [r]; exact h,by rw [e]; exact p⟩
  exact ⟨(C,B),mem_filter.mpr ⟨mem_univ _,t⟩,Prod.ext e r⟩

include g c pay in
theorem combined_with :
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        (d^13 + d^14 + d^24) * Y := by
  obtain ⟨fm,m⟩ := memberships g c pay
  obtain ⟨fi,i⟩ := incidences g c pay
  have u := Nat.add_le_add (Nat.add_le_add (Arbitrary.reduce_with c (distinct g) pay) m) i
  rw [← add_mul,← add_mul] at u
  refine ⟨by rw [diagram_eq g]; exact (finite_features F).image _,fm,fi,?_⟩
  rwa [diagram_card g,card_features]

/-- A bound G r² on every generic diagram of r ≤ n lines gives a bound
K G n² (1 + ⌊log₂ n⌋) on all three counts for arbitrary n lines.
The constant K is independent of G and n. -/
theorem combined_transfer :
    ∃ K : ℕ, 0 < K ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ G : ℕ, 1 ≤ G → GenericCost L.card G →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        K * transferCost L.card G := by
  obtain ⟨d,pos,use⟩ := fixed_allowance
  refine ⟨d^13 + d^14 + d^24,by positivity,?_⟩
  intro L ne h G one generic
  choose F g using fun i : L => realization (h i.val i.property)
  have a : 1 ≤ Fintype.card ↥L := by simpa using Finset.card_pos.mpr ne
  haveI : Nonempty ↥L := Fintype.card_pos_iff.mp a
  have h₀ : GenericCost (Fintype.card ↥L) G := by rw [Fintype.card_coe]; exact generic
  have c := use one (h₀.near F)
  have v := combined_with g c (payment c (distinct g))
  rwa [Fintype.card_coe] at v

end Voronoi.Lines
