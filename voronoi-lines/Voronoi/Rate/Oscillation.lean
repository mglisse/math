import Voronoi.Rate.Guard
import Voronoi.Rate.Root

/-!
# Small motion of a bounded continuous algebraic root
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context

namespace Bands

variable {K p u v r : ℝ} {Y : ℝ → ℝ} {V : Finset ℕ}
variable {P : Bivar A} {a : A}

noncomputable def indices (P : Bivar A) :=
  P.support.biUnion (fun j => (P.coeff j).support)

noncomputable def piece (P : Bivar A) (a : A) (i : ℕ) : ℝ[X] :=
  ∑ j ∈ P.support, monomial j (Bivar.constant P (j,i) a)

theorem deg (i) : (piece P a i).degree < ↑(P.natDegree+1) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  unfold piece
  rw [finset_sum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have h := le_natDegree_of_mem_supp j hj
  rw [coeff_monomial,if_neg (by omega)]

theorem collect (t y : ℝ) :
    up ((line A).read a t) y P =
      ∑ i ∈ indices P, (piece P a i).eval y * t^i := by
  rw [Bivar.expand,Bivar.terms,Finset.sum_filter_of_ne (by
        intro i _ ne
        exact fun h => ne (by simp [Bivar.term,h])),Bivar.atoms,Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold piece
  change _ = (evalRingHom y) _ * _
  rw [map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  change _ = eval y _ * _
  rw [eval_monomial]
  unfold Bivar.term
  ring

theorem height (P : Bivar A) (a : A) (kn : 1 ≤ K) :
    ∃ H : ℕ → ℝ,
      (∀ i ∈ indices P, ∀ z, |z| ≤ K → |(piece P a i).eval z| ≤ H i) ∧
      (∀ i ∈ indices P, ∃ z, |z| ≤ K ∧ H i = |(piece P a i).eval z|) ∧
      (∀ x, P.map ((line A).read a x) ≠ 0 → ∃ i ∈ indices P, 0 < H i) := by
  have b : -K < K := by linarith
  choose z hz maxz using fun i => isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr b.le) ((piece P a i).continuous.abs.continuousOn)
  let H (i : ℕ) := |(piece P a i).eval (z i)|
  have bound (i) (t : ℝ) (ht : |t| ≤ K) :
      |(piece P a i).eval t| ≤ H i := maxz i (abs_le.mp ht)
  refine ⟨H,fun i _ => bound i,fun i _ => ⟨z i,abs_le.mpr (hz i),rfl⟩,?_⟩
  intro x nz
  by_contra! h
  apply nz
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Icc_infinite b).mono ?_
  intro t ht
  change eval t _ = eval t _
  rw [← at_real,collect,eval_zero]
  refine sum_eq_zero fun i hi => ?_
  have e := abs_nonpos_iff.mp ((bound i t (abs_le.mpr ht)).trans (h i hi))
  rw [e,zero_mul]

def Quiet (P : Bivar A) (a : A) (K p u v : ℝ) :=
  ∀ (Y : ℝ → ℝ), ContinuousOn Y (Icc u v) → (∀ t ∈ Icc u v, |Y t| ≤ K) →
    (∃ x, P.map ((line A).read a x) ≠ 0) →
    (∀ t ∈ Icc u v, up ((line A).read a t) (Y t) P = 0) →
    ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |Y x - Y y| < 1 / p

theorem quiet (P : Bivar A) (kn : 1 ≤ K) :
    ∃ k : ℕ, ∀ (p : ℝ), 2 ≤ p → ∀ a : A, ∃ C : Finset ℝ,
      C.card ≤ (indices P).card^2 ∧
      ∀ u v, 0 < u → Safe C (p^k) u v → Quiet P a K p u v := by
  let V := indices P
  let n := P.natDegree+1
  obtain ⟨k,g⟩ := scale_bound K V.card n
  refine ⟨k,fun p pp a => ?_⟩
  have hp : 1 ≤ p := by linarith
  obtain ⟨H,b,h,nz⟩ := height P a kn
  have pn : 1 ≤ n := Nat.succ_pos _
  obtain ⟨C,c,w⟩ := power_cuts V H (scale_one kn hp pn)
  refine ⟨C,c,?_⟩
  rintro u v pu safe Y cont range ⟨t,nt⟩ eq x hx y hy
  by_contra! gap
  obtain ⟨i,hi,j,hj,d,t,ht,f⟩ := power_pair
    (Q:=piece P a) (fun i _ => deg _) pn kn hp range cont pu hx hy gap
    (fun s hs => (collect s (Y s)).symm.trans (eq s hs)) (nz t nt) b h
  obtain ⟨z,hz,near⟩ := w _ hi _ hj d t (pu.trans_le ht.1) f
  exact safe _ ht _ hz (near.mono (g p pp))

theorem quiet_list (s : Finset (Bivar A)) (kn : 1 ≤ K) :
    ∃ k m : ℕ, ∀ (p : ℝ), 2 ≤ p → ∀ a : A, ∃ C : Finset ℝ, C.card ≤ m ∧
      ∀ u v, 0 < u → Safe C (p^k) u v → ∀ P ∈ s, Quiet P a K p u v := by
  choose l w using fun P : Bivar A => quiet P kn
  refine ⟨s.sup l,∑ P ∈ s, (indices P).card^2,fun p pp a => ?_⟩
  choose D d g using fun P => w P p pp a
  obtain ⟨C,c,f⟩ := merge_cuts s D l
  exact ⟨C, c.trans (Finset.sum_le_sum (fun i _ => d i)),fun u v pu safe P hp =>
    g P u v pu (f p (by linarith) u v safe P hp)⟩

end Bands


end Voronoi.Rate
