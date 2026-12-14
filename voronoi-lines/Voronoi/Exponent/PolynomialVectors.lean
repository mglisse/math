import Voronoi.Exponent.GeometricTests
import Voronoi.RealAlgebra.Paths

/-!
# Polynomial coordinates for Voronoi tests
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

def vector (D : Context A W R) (X : A → W → R3) :=
  ∀ e : A → R3, D.scalar (fun a w => inner ℝ (X a w) (e a))

theorem vector_const (D : Context A W R) (X : A → R3) : D.vector (fun a _ => X a) :=
  fun e => D.scalar_const (fun a => inner ℝ (X a) (e a))

namespace vector

theorem lift (p : D.vector X) : D.next.vector (fun a w => X a w.1) :=
  fun e => (p e).lift

theorem add (p : D.vector X) (q : D.vector Y) :
    D.vector (fun a w => X a w + Y a w) := by
  intro e
  simp only [inner_add_left]
  exact (p e).add (q e)

theorem sub (p : D.vector X) (q : D.vector Y) :
    D.vector (fun a w => X a w - Y a w) := by
  intro e
  simp only [inner_sub_left]
  exact (p e).sub (q e)

theorem smul (p : D.vector X) (s : D.scalar f) :
    D.vector (fun a w => f a w • X a w) := by
  intro e
  simp only [real_inner_smul_left]
  exact s.mul (p e)

theorem dot (p : D.vector X) (q : D.vector Y) :
    D.scalar (fun a w => inner ℝ (X a w) (Y a w)) := by
  let k := Frame.euclidean
  have eq (x y : R3) : inner ℝ x y = inner ℝ y k.N * inner ℝ x k.N +
      inner ℝ y k.T * inner ℝ x k.T + inner ℝ y k.e * inner ℝ x k.e := by
    conv_lhs => rw [k.split y]
    rw [inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right]
  conv => arg 2; ext a w; rw [eq]
  exact (((q (fun _ => k.N)).mul (p (fun _ => k.N))).add
    ((q (fun _ => k.T)).mul (p (fun _ => k.T)))).add
    ((q (fun _ => k.e)).mul (p (fun _ => k.e)))

theorem square (p : D.vector X) : D.scalar (fun a w => ‖X a w‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using p.dot p

theorem eq (p : D.vector X) (q : D.vector Y) : D.formula (fun a w => X a w = Y a w) := by
  simpa only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] using (p.sub q).square.zero

theorem norm_le (p : D.vector X) (t : D.scalar f) :
    D.formula (fun a w => ‖X a w‖ ≤ f a w) := by
  refine (((D.scalar_real 0).le t).and (p.square.le (t.pow 2))).congr ?_
  intro a w
  exact ⟨fun h => le_of_sq_le_sq h.2 h.1,fun h => ⟨(norm_nonneg _).trans h,
    pow_le_pow_left₀ (norm_nonneg _) h 2⟩⟩

theorem le_norm (p : D.vector X) (t : D.scalar f) :
    D.formula (fun a w => f a w ≤ ‖X a w‖) := by
  refine ((t.le (D.scalar_real 0)).or ((t.pow 2).le p.square)).congr ?_
  intro a w
  exact ⟨fun h => h.elim (fun l => l.trans (norm_nonneg _))
    (fun r => le_of_sq_le_sq r (norm_nonneg _)), fun h =>
      (le_total (f a w) 0).imp_right fun l => pow_le_pow_left₀ l h 2⟩

theorem z (p : D.vector X) (N : A → R3) :
    D.scalar (fun a w => Height.z (N a) (X a w)) :=
  (D.vector_const N).dot p

theorem horizontal (p : D.vector X) (N : A → R3) :
    D.vector (fun a w => Height.h (N a) (X a w)) :=
  p.sub ((D.vector_const N).smul (p.z N))

theorem station (p : D.vector X) (L : A → Site R3) :
    D.scalar (fun a w => (L a).station (X a w)) :=
  (D.vector_const (fun a => (L a).u)).dot p

theorem foot (p : D.vector X) (L : A → Site R3) :
    D.vector (fun a w => (L a).foot (X a w)) :=
  (D.vector_const (fun a => (L a).p)).add
    ((D.vector_const (fun a => (L a).u)).smul (p.station L))

theorem score (p : D.vector X) (L : A → Site R3) :
    D.scalar (fun a w => (L a).score (X a w)) :=
  (((D.vector_const (fun a => (L a).p)).dot p).sub
    (D.scalar_const (fun a => ‖(L a).p‖^2/2))).add (((p.station L).pow 2).div (fun _ => 2))

theorem physical (p : D.vector X) (s : A → Scale R3) :
    D.vector (fun a w => (s a).physical (X a w)) := by
  intro e
  simp only [Scale.physical,ContinuousLinearMap.smul_apply,real_inner_smul_left,Scale.dotJ]
  exact (D.scalar_const (fun a => (s a).D)).mul (p (fun a => (s a).J (e a)))

theorem scaled_score (p : D.vector X) (s : A → Scale R3) (L : A → Site R3) :
    D.scalar (fun a w => (s a).f (L a) (X a w)) :=
  ((p.physical s).score L).div (fun a => (s a).D^2)

end vector

end Voronoi.RealAlgebra.Context
