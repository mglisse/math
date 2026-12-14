import Voronoi.Rate.Root

/-!
# The height balance constant is independent of the number of labels
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


namespace Tower

open Context Exponent.Monomials

variable {G : Type 1} {b : G → ℕ} {P : G → ℝ → ℝ → ℝ → Prop}

theorem uniform.balanced
    (h : axis.next.next.uniform b (fun g w => P g w.1.1 w.1.2 w.2))
    (pos : ∀ g t r x, P g t r x → 0 < r) :
    ∃ B l : ℕ, 1 ≤ B ∧ ∀ g, ∃ C : Finset ℝ, C.card ≤ (b g+2)^l ∧
    ∀ u v : ℝ, 0 < u → (∀ z ∈ Icc u v, z ∉ C) →
      (∃ t ∈ Icc u v, ∃ r x, P g t r x) →
      ∃ Y W : ℝ → ℝ, Piece Y (B:ℝ) B u v ∧ ContinuousOn W (Icc u v) ∧
        ∀ t ∈ Icc u v, P g t (Y t) (W t) := by
  obtain ⟨A,s,k,r⟩ := h
  let S := axis.next.basis s
  obtain ⟨B,T,balance⟩ := Bivar.balanced_signs (probes S)
  obtain ⟨l,cuts⟩ := algebraic S T (k+(k+k))
  refine ⟨B+1,l,by omega,fun g => ?_⟩
  obtain ⟨I,_,_,p,size,d⟩ := r g
  have n : Fintype.card (I × I × I) ≤ (b g+2)^(k+(k+k)) := by
    rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add]
    exact Nat.mul_le_mul size (Nat.mul_le_mul size size)
  obtain ⟨C,m,z⟩ := cuts (by omega) n (data3 p)
  refine ⟨C,m,?_⟩
  rintro u v pu clear ⟨t,ht,r,x,gp⟩
  obtain ⟨e,y,hit,py,Y,cy,step⟩ := z clear t ht r
  obtain ⟨i,j,diff,di,dj,matchAt⟩ := balance _ t y (pu.trans_le ht.1)
    (py (pos g t r x gp)) hit
  let U := {z | axis.next.ready s p (t,r) z}
  obtain ⟨W,f,q⟩ := section_on (D:=axis.next) (V:=U) (s:=s) (p:=p) (v:=(t,r))
    (fun _ m => m) x
  have sub : MapsTo (fun w => (w,Y w)) (Icc u v) U := fun w hw => (step w hw).1
  have good (w) (m : w ∈ Icc u v) : P g w (Y w) (W (w,Y w)) :=
    (d ((t,r),x) ((w,Y w),W (w,Y w))
      (fun i => Agrees.mono (q _ (sub m) i) (enrich_contains s))).mp gp
  refine ⟨Y,fun w => W (w,Y w),⟨cy,i,j,diff,by omega,by omega,?_⟩,
    f.comp (continuousOn_id.prodMk cy) sub,good⟩
  intro w m
  exact ⟨pos _ _ _ _ (good w m),(matchAt w (Y w) (step w m).2).mono
    (Nat.cast_le.mpr (Nat.le_succ B))⟩

end Tower

end Voronoi.Rate
