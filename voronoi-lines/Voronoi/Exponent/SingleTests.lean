import Voronoi.Exponent.WinTests

/-!
# The signed component bound and the close test

The parameter type packages lists of bounded length with arbitrary
label sets. A single formula covers all choices of the parameters.
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

structure Single (n : ℕ) where
  ι : Type
  V : Finset ι
  small : V.card ≤ n
  L : ι → Site R3
  i : ι
  j : ι

structure Signed (n : ℕ) extends Single n where
  b : ι → Bool

theorem signed_paths (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a : Signed n, ∃ tag : R3 → Fin m, ∀ x y,
      LiftedSlice.Win a.L a.V a.b a.i a.j x → tag x = tag y →
      JoinedIn {z | LiftedSlice.Win a.L a.V a.b a.i a.j z} x y :=
  space_bound (A:=Signed n) (P:=fun a x => LiftedSlice.Win a.L a.V a.b a.i a.j x)
    ((xyz_poly (Signed n)).signed (fun a => a.V) (fun a => a.small)
      (fun a => a.i) (fun a => a.j) (fun a => a.L) (fun a => a.b))

theorem lifted (q : ℕ) : ∃ m, LiftedSlice.Uniform R3 q m := by
  obtain ⟨m,pos,g⟩ := signed_paths (9*q+6)
  refine ⟨m,pos,?_⟩
  intro ι L _ V small b
  have pair (i j : ι) := g ⟨⟨ι,V,small,L,i,j⟩,b⟩
  choose t h using pair
  exact ⟨t,fun i _ j _ x y hx _ eq => h i j x y hx eq⟩

structure Close (n : ℕ) extends Single n where
  s : Scale R3
  f : Frame R3
  O : R3
  T : R3
  ξ : ℝ

theorem close_formula (n : ℕ) :
    (line (Close n)).next.formula (fun a w =>
      Local.Hit a.s a.f a.O a.T a.L a.V a.i a.j a.ξ w.1 w.2) := by
  let D := line (Close n)
  have t := (scalar_line (Close n)).lift
  have y := D.last
  have bound := (D.next.scalar_const (fun a => a.ξ)).mul t
  refine (y.abs_le bound).and ?_
  apply formula.exists_real
  refine (D.next.last.abs_le bound.lift).and ?_
  have X : D.next.next.vector (fun a w =>
      a.O + Local.disp a.f a.T w.1.1 w.1.2 w.2) :=
    (D.next.next.vector_const (fun a => a.O)).add
      ((((D.next.next.vector_const (fun a => a.T)).smul t.lift).add
      ((D.next.next.vector_const (fun a => a.f.N)).smul y.lift)).add
      ((D.next.next.vector_const (fun a => a.f.e)).smul D.next.last))
  exact X.pair (fun a => a.s) (fun a => a.V) (fun a => a.small)
    (fun a => a.i) (fun a => a.j) (fun a => a.L)

theorem close_choice (n : ℕ) : ∃ m : ℕ, ∀ a : Close n, ∃ C : Finset ℝ, C.card ≤ m ∧
    ChoiceOff (Local.Hit a.s a.f a.O a.T a.L a.V a.i a.j a.ξ) C :=
  choice (A:=Close n) (F:=fun a => Local.Hit a.s a.f a.O a.T a.L a.V a.i a.j a.ξ)
    (close_formula n)

theorem simultaneous {ι : Type} (V : Finset ι) (P : ι → Finset ℝ → Prop)
    (many : V.card ≤ n) (each : ∀ i, ∃ C : Finset ℝ, C.card ≤ m ∧ P i C)
    (mono : ∀ i C E, C ⊆ E → P i C → P i E) :
    ∃ C : Finset ℝ, C.card ≤ n*m ∧ ∀ i ∈ V, P i C := by
  choose C size good using each
  refine ⟨V.biUnion C,Finset.card_biUnion_le.trans ?_,?_⟩
  · exact (sum_le_sum (g:=fun _ => m) (fun i _ => size i)).trans
      (by simpa using Nat.mul_le_mul_right m many)
  · exact fun i hi => mono _ _ _ (fun _ m => Finset.mem_biUnion.mpr ⟨i,hi,m⟩) (good i)

theorem all_choices (n : ℕ) : ∃ m : ℕ, ∀ {ι : Type} (V : Finset ι), V.card ≤ n →
    ∀ (s : Scale R3) (f : Frame R3) (O T : R3) (L : ι → Site R3) (ξ : ℝ),
    ∃ C : Finset ℝ, C.card ≤ m ∧ ∀ i ∈ V, ∀ j ∈ V, ChoiceOff (Local.Hit s f O T L V i j ξ) C := by
  obtain ⟨m,h⟩ := close_choice n
  refine ⟨n*n*m,?_⟩
  intro ι V size s f O T L ξ
  have prod : (V ×ˢ V).card ≤ n*n := by rw [card_product]; exact Nat.mul_le_mul size size
  obtain ⟨C,c,w⟩ := simultaneous (V ×ˢ V) (fun x => ChoiceOff (Local.Hit s f O T L V x.1 x.2 ξ))
    prod (fun x => h ⟨⟨ι,V,size,L,x.1,x.2⟩,s,f,O,T,ξ⟩)
    (fun _ _ _ sub g _ _ free => g (fun t ht mem => free t ht (sub mem)))
  exact ⟨C,c,fun i hi j hj => w (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)⟩

end Voronoi.RealAlgebra.Context
