import Voronoi.LinearSlice.Affine

/-!
# Return paths preserving the signs for four tested lines
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}

open RealAlgebra RealAlgebra.Context

/-- Two strict signs locate an intermediate line relative to the
endpoints. The third, weak sign specifies the side of the crossing. -/
abbrev Bits := Bool × Bool × Bool

def bits (f : View) (M : Site R3) (P Q : R3) : Bits :=
  (decide (f.dx M P < 0),decide (0 < f.dx M Q),decide (0 ≤ f.det M P Q))

def holds (f : View) (M : Site R3) (P Q : R3) (d : Bits) :=
  (d.1 = true → f.dx M P < 0) ∧ (d.2.1 = true → 0 < f.dx M Q) ∧
    side d.2.2 (f.det M P Q)

theorem bits_true (f : View) (M : Site R3) (P Q : R3) :
    holds f M P Q (bits f M P Q) := by
  refine ⟨of_decide_eq_true,of_decide_eq_true,?_⟩
  simp only [bits,side,decide_eq_true_eq]
  split <;> order

def Test (f : View) (A : α → Site R3) (V : Finset α) (s : α → Bool)
    (i j : α) (B : α → Bits) (X : R3) :=
  Win A V s i j X ∧ ∀ k ∈ V, holds f (A k) ((A i).foot X) ((A j).foot X) (B k)

structure Input extends Signed 4 where
  view : View
  mask : ι → Bits

section Formulas

variable {T S R : Type*} [CommRing R] {K : Context T S R}
variable {U V : T → S → R3}

theorem projected (p : K.vector U) (v : T → View) (M : T → Site R3) :
    K.vector (fun a w => place (M a) (v a).U ((v a).Z (U a w))) := by
  have t := ((p (fun a => (v a).U)).sub
    (K.scalar_const (fun a => inner ℝ (M a).p (v a).U))).div
    (fun a => inner ℝ (M a).u (v a).U)
  exact (K.vector_const (fun a => (M a).p)).add ((K.vector_const (fun a => (M a).u)).smul t)

theorem flags (p : K.vector U) (q : K.vector V)
    (v : T → View) (M : T → Site R3) (d : T → Bits) :
    K.formula (fun a w => holds (v a) (M a) (U a w) (V a w) (d a)) := by
  have dx {X} (t : K.vector X) : K.scalar (fun a w => (v a).dx (M a) (X a w)) :=
    (t (fun a => (v a).W)).sub (projected t v M (fun a => (v a).W))
  have dy {X} (t : K.vector X) : K.scalar (fun a w => (v a).dy (M a) (X a w)) :=
    (t (fun a => (v a).D)).sub (projected t v M (fun a => (v a).D))
  have e := ((dx q).mul (dy p)).sub ((dx p).mul (dy q))
  exact ((K.fixed (fun a => (d a).1 = true)).imp ((dx p).lt (K.scalar_real 0))).and
    (((K.fixed (fun a => (d a).2.1 = true)).imp (dx q).pos).and (e.side fun a => (d a).2.2))

end Formulas

theorem paths : ∃ n : ℕ, 1 ≤ n ∧ ∀ a : Input, ∃ tag : R3 → Fin n, ∀ x y,
    Test a.view a.L a.V a.b a.i a.j a.mask x → tag x = tag y →
    JoinedIn {z | Test a.view a.L a.V a.b a.i a.j a.mask z} x y := by
  refine space_bound (A:=Input) (P:=fun a => Test a.view a.L a.V a.b a.i a.j a.mask) ?_
  have p := xyz_poly Input
  refine (p.signed (fun a => a.V) (fun a => a.small)
    (fun a => a.i) (fun a => a.j) (fun a => a.L) (fun a => a.b)).and ?_
  refine formula.bounded (ι:=fun a : Input => a.ι) (fun a => a.V) (fun a => a.small) (fun a => a.i) ?_
  intro k
  exact flags (p.foot (fun a => a.L a.i)) (p.foot (fun a => a.L a.j))
    (fun a => a.view) (fun a => a.L (k a)) (fun a => a.mask (k a))

end
end Voronoi.LinearSlice
