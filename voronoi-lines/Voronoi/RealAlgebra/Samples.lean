import Voronoi.RealAlgebra.Projection

/-!
# Algebraic sample points

For a bounded open interval use Rolle on the product of the two
endpoint polynomials. For an exterior interval move its endpoint
outward by one. The list is uniform in the coefficients.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

noncomputable def samples (s : Finset R[X]) : Finset R[X] :=
  insert X (s ∪ ((s.image fun p => p.comp (X+1)) ∪
    (s.image fun p => p.comp (X-1)) ∪ (s ×ˢ s).image fun t => derivative (t.1*t.2)))

theorem samples_self (hp : p ∈ s) : p ∈ samples s :=
  Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hp))

theorem sample_right (ha : a ∈ zeros s σ) (clear : x ∉ zeros s σ) :
    a+1 ∈ zeros (samples s) σ := by
  obtain ⟨p,hp,nz,e⟩ := mem_zeros.mp ha
  have up_eq (z) : up σ z (p.comp (X-1)) = up σ (z-1) p := by
    rw [at_real,map_comp,eval_comp,Polynomial.map_sub,map_X,Polynomial.map_one,
      eval_sub,eval_X,eval_one,at_real]
  refine mem_zeros.mpr ⟨p.comp (X-1),?_,?_,by rw [up_eq,add_sub_cancel_right,e]⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
      (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hp)))))))
  · intro z
    apply clear
    exact mem_zeros.mpr ⟨_,hp,nz,by rw [← add_sub_cancel_right x 1,← up_eq,at_real,z,eval_zero]⟩

theorem sample_left (hb : b ∈ zeros s σ) (clear : x ∉ zeros s σ) :
    b-1 ∈ zeros (samples s) σ := by
  obtain ⟨p,hp,nz,e⟩ := mem_zeros.mp hb
  have up_eq (z) : up σ z (p.comp (X+1)) = up σ (z+1) p := by
    rw [at_real,map_comp,eval_comp,Polynomial.map_add,map_X,Polynomial.map_one,
      eval_add,eval_X,eval_one,at_real]
  refine mem_zeros.mpr ⟨p.comp (X+1),?_,?_,by rw [up_eq,sub_add_cancel,e]⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
      (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hp)))))))
  · intro z
    apply clear
    exact mem_zeros.mpr ⟨_,hp,nz,by rw [← sub_add_cancel x 1,← up_eq,at_real,z,eval_zero]⟩

theorem sample_mid (ha : a ∈ zeros s σ) (hb : b ∈ zeros s σ) (lt : a < b) :
    ∃ c ∈ Ioo a b, c ∈ zeros (samples s) σ := by
  obtain ⟨p,hp,nz,e⟩ := mem_zeros.mp ha
  obtain ⟨q,hq,nq,f⟩ := mem_zeros.mp hb
  have pos := degree_positive (σ:=σ) (p:=p*q) (x:=a) (by
    rw [Polynomial.map_mul]; exact mul_ne_zero nz nq) (by rw [map_mul,e,zero_mul])
  obtain ⟨c,m,h⟩ := mean_value σ (p*q) lt
  rw [map_mul,map_mul,e,f,zero_mul,mul_zero,sub_zero] at h
  refine ⟨c,m,mem_zeros.mpr ⟨derivative (p*q),?_,?_,
    (mul_eq_zero.mp h.symm).resolve_right (sub_pos.mpr lt).ne'⟩⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
      (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩)))))
  · intro eq
    rw [← derivative_map] at eq
    exact pos.ne' (natDegree_eq_zero_of_derivative_eq_zero eq)

theorem sample (s : Finset R[X]) (σ : R →+* ℝ) (x : ℝ) :
    ∃ y ∈ zeros (samples s) σ, Agrees s (up σ x) (up σ y) := by
  by_cases root : x ∈ zeros s σ
  · obtain ⟨p,hp,nz,e⟩ := mem_zeros.mp root
    exact ⟨x,mem_zeros.mpr ⟨p,samples_self hp,nz,e⟩,.refl _ _⟩
  obtain ⟨L,lo⟩ := (zeros s σ).bddBelow
  obtain ⟨H,hi⟩ := (zeros s σ).bddAbove
  let l := min L (min x 0)-2
  let r := max H (max x 0)+2
  have ml := min_le_left L (min x 0)
  have mr := min_le_right L (min x 0)
  have pl := le_max_left H (max x 0)
  have pr := le_max_right H (max x 0)
  obtain ⟨a,b,ax,xb,left,right,g⟩ := stops root (show l < x by unfold l; grind)
    (show x < r by unfold r; grind)
  have sel : ∃ c ∈ Ioo a b, c ∈ zeros (samples s) σ := by
    rcases left with rfl|e <;> rcases right with rfl|f
    · exact ⟨0,⟨by unfold l; grind,by unfold r; grind⟩,
        mem_zeros.mpr ⟨X,Finset.mem_insert_self _ _,by simp,by simp⟩⟩
    · have h : L ≤ b := lo f
      exact ⟨b-1,⟨by unfold l; linarith,by linarith⟩,sample_left f root⟩
    · have h : a ≤ H := hi e
      exact ⟨a+1,⟨by linarith,by unfold r; linarith⟩,sample_right e root⟩
    · exact sample_mid e f (ax.trans xb)
  obtain ⟨c,m,t⟩ := sel
  exact ⟨c,t,agrees_without_zero fun z hz => g z
    (Set.ordConnected_Ioo.uIcc_subset ⟨ax,xb⟩ m hz)⟩

end Voronoi.RealAlgebra
