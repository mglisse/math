import Voronoi.Exponent.BalanceSigns

/-!
# Uniform choice of two coordinates with height control
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

open Monomials

open Polynomial in
theorem control_algebraic (s t : Finset R[X]) :
    ∃ U : Finset R, ∀ {σ : R →+* ℝ} {V : Set ℝ} {ρ : ℝ → R →+* ℝ},
    Varies V ρ → (∀ i ∈ V, Agrees U σ (ρ i)) → ∀ x : ℝ,
    ∃ y ∈ zeros (samples s) σ, Agrees s (up σ x) (up σ y) ∧
    ∃ Y : ℝ → ℝ, ContinuousOn Y V ∧ ∀ i ∈ V,
      Agrees s (up σ x) (up (ρ i) (Y i)) ∧ Agrees t (up σ y) (up (ρ i) (Y i)) := by
  obtain ⟨U,ctrl⟩ := control (enrich (samples s ∪ t))
  refine ⟨U,?_⟩
  intro σ V ρ move k x
  obtain ⟨y,hit,e,Y,cy,z⟩ := ctrl.algebraic move k x
  exact ⟨y,hit,e,Y,cy,fun i hi =>
    ⟨e.trans ((z i hi).left.mono (fun _ hw => samples_self hw)),(z i hi).right⟩⟩

/-- A witness on a cut-free positive interval extends to a continuous
choice there. The same two distinct monomials control the first output
coordinate on the whole interval. -/
theorem balanced_choice {P : A → ℝ → ℝ → ℝ → Prop}
    (h : (line A).next.next.formula (fun a w => P a w.1.1 w.1.2 w.2))
    (pos : ∀ a t r x, P a t r x → 0 < r) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a, ∃ C : Finset ℝ, C.card ≤ m ∧
    ∀ u v : ℝ, 0 < u → (∀ z ∈ Icc u v, z ∉ C) →
      (∃ t ∈ Icc u v, ∃ r x, P a t r x) →
      ∃ Y W : ℝ → ℝ, Piece Y (m:ℝ) m u v ∧ ContinuousOn W (Icc u v) ∧
        ∀ t ∈ Icc u v, P a t (Y t) (W t) := by
  obtain ⟨p,hp⟩ := h
  let s : Finset (Bivar A) := insert Polynomial.X (tests p)
  obtain ⟨B,T,b⟩ := Bivar.balanced_signs (samples s)
  obtain ⟨U,ctrl⟩ := control_algebraic s T
  obtain ⟨n,cuts⟩ := uniform_line U
  let m := max 1 (max B n)
  have bm : B ≤ m := le_trans (le_max_left B n) (le_max_right _ _)
  refine ⟨m,le_max_left _ _,?_⟩
  intro a
  obtain ⟨C,c,k⟩ := cuts a
  refine ⟨C,c.trans ((le_max_right B n).trans (le_max_right _ _)),?_⟩
  rintro u v pu clear ⟨t,ht,r,x,g⟩
  have move := varies_line a (Icc u v)
  obtain ⟨y,hit,e,Y,cy,z⟩ := ctrl move (k clear t ht) r
  have py : 0 < y := by
    have d := (e Polynomial.X (mem_insert_self _ _)).pos
    rw [up_X,up_X] at d
    exact d.mp (pos a t r x g)
  obtain ⟨i,j,d,di,dj,matchAt⟩ := b a t y (pu.trans_le ht.1) py hit
  have rest (l) (hl : l ∈ Icc u v) :
      Agrees (tests p) (up ((line A).read a t) r) (up ((line A).read a l) (Y l)) :=
    (z l hl).1.mono (subset_insert _ _)
  obtain ⟨W,cw,test⟩ := select (move.extend cy) rest x
  have good (l) (hl : l ∈ Icc u v) : P a l (Y l) (W l) :=
    (hp a ((t,r),x) ((l,Y l),W l) (test l hl)).mp g
  refine ⟨Y,W,⟨cy,i,j,d,di.trans bm,dj.trans bm,?_⟩,cw,good⟩
  intro l hl
  exact ⟨pos _ _ _ _ (good l hl),
    (matchAt l (Y l) (z l hl).2).mono (Nat.cast_le.mpr bm)⟩

end Voronoi.RealAlgebra.Context
