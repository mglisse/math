import Voronoi.RealAlgebra.Remainders

/-!
# Intervals between consecutive real roots
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

noncomputable def zeros (s : Finset R[X]) (σ : R →+* ℝ) :=
  s.biUnion fun p => (p.map σ).roots.toFinset

theorem mem_zeros : x ∈ zeros s σ ↔ ∃ p ∈ s, p.map σ ≠ 0 ∧ up σ x p = 0 := by
  simp only [zeros,Finset.mem_biUnion,Multiset.mem_toFinset,at_real]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  by_cases z : p.map σ = 0
  · simp [z]
  · simp only [mem_roots z,IsRoot.def,z,ne_eq,not_false_eq_true,true_and]

theorem card_zeros (s : Finset R[X]) (σ : R →+* ℝ) :
    (zeros s σ).card ≤ ∑ p ∈ s, p.natDegree := by
  apply Finset.card_biUnion_le.trans
  exact sum_le_sum fun p _ => (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le)

theorem stops {C : Finset ℝ} (clear : x ∉ C) (l : a < x) (r : x < b) :
    ∃ u v, u < x ∧ x < v ∧ (u = a ∨ u ∈ C) ∧ (v = b ∨ v ∈ C) ∧
      ∀ z ∈ Ioo u v, z ∉ C := by
  let L := (insert a C).filter fun z => z < x
  let H := (insert b C).filter fun z => x < z
  have ll : L.Nonempty := ⟨a,mem_filter.mpr ⟨mem_insert_self _ _,l⟩⟩
  have hh : H.Nonempty := ⟨b,mem_filter.mpr ⟨mem_insert_self _ _,r⟩⟩
  obtain ⟨u,i,hi⟩ := L.exists_max_image (fun z => z) ll
  obtain ⟨v,j,hj⟩ := H.exists_min_image (fun z => z) hh
  obtain ⟨m,n⟩ := mem_filter.mp i
  obtain ⟨g,t⟩ := mem_filter.mp j
  refine ⟨u,v,n,t,mem_insert.mp m,mem_insert.mp g,?_⟩
  intro z h hz
  rcases lt_trichotomy z x with p|rfl|p
  · exact h.1.not_ge (hi z (mem_filter.mpr ⟨Finset.mem_insert_of_mem hz,p⟩))
  · exact clear hz
  · exact h.2.not_ge (hj z (mem_filter.mpr ⟨Finset.mem_insert_of_mem hz,p⟩))

theorem same_without_zero {F : ℝ → ℝ} (cont : Continuous F)
    (clear : ∀ t ∈ Set.uIcc x y, F t ≠ 0) : Same (F x) (F y) := by
  have e : (0:ℝ) ∉ Set.uIcc (F x) (F y) := by
    intro m
    obtain ⟨z,h,p⟩ := intermediate_value_uIcc
      (a:=x) (b:=y) cont.continuousOn m
    exact clear z h p
  rw [Set.mem_uIcc] at e
  constructor <;> grind

theorem agrees_without_zero (clear : ∀ z ∈ Set.uIcc x y, z ∉ zeros s σ) :
    Agrees s (up σ x) (up σ y) := by
  intro p hp
  by_cases nz : p.map σ = 0
  · rw [at_real,at_real,nz,eval_zero,eval_zero]
  · exact same_without_zero (continuous_up σ p) fun z h eq =>
      clear z h (mem_zeros.mpr ⟨p,hp,nz,eq⟩)

theorem weak_without_zero (clear : ∀ z ∈ Set.uIcc x y, z ≠ y → z ∉ zeros s σ) :
    WeakAt s σ x y := by
  intro p hp
  by_cases nz : p.map σ = 0
  · exact .inr (by rw [at_real,nz,eval_zero])
  by_cases e : up σ y p = 0
  · exact .inr e
  · exact .inl (same_without_zero (continuous_up σ p) fun z h eq =>
      clear z h (fun same => e (same ▸ eq)) (mem_zeros.mpr ⟨p,hp,nz,eq⟩))

theorem weak_left (l : a < x) (r : x < b) (clear : ∀ z ∈ Ioo a b, z ∉ zeros s σ) :
    WeakAt s σ x a := by
  apply weak_without_zero
  rw [Set.uIcc_of_ge l.le]
  exact fun z h ne => clear z ⟨h.1.lt_of_ne (Ne.symm ne),h.2.trans_lt r⟩

theorem weak_right (l : a < x) (r : x < b) (clear : ∀ z ∈ Ioo a b, z ∉ zeros s σ) :
    WeakAt s σ x b := by
  apply weak_without_zero
  rw [Set.uIcc_of_le r.le]
  exact fun z h ne => clear z ⟨l.trans_le h.1,h.2.lt_of_ne ne⟩

theorem WeakAt.transfer (h : WeakAt s σ x y) (i : Agrees s (up σ x) (up τ a))
    (j : Agrees s (up σ y) (up τ b)) : WeakAt s τ a b :=
  fun p hp => (h p hp).imp (fun g => (i p hp).symm.trans (g.trans (j p hp)))
    ((j p hp).zero.mp ·)

end Voronoi.RealAlgebra
