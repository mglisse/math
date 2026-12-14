import Voronoi.RealAlgebra.Selection

/-!
# Families of polynomial tests with arbitrary parameters

A tuple of real variables has a ring of formulas. The coefficients
may be arbitrary functions of the parameters, including all site
coordinates and choices of frames. The number of tests is uniform
over the parameter type.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

structure Context (A W R : Type*) [CommRing R] where
  read : A → W → R →+* ℝ
  const : ∀ f : A → ℝ, ∃ p, ∀ a w, read a w p = f a

namespace Context

variable {A W : Type*}

noncomputable def line (A : Type*) : Context A ℝ (A → ℝ)[X] where
  read a w := up (Pi.evalRingHom (fun _ : A => ℝ) a) w
  const f := ⟨C f,fun _ _ => up_C _ _ _⟩

noncomputable def next (D : Context A W R) : Context A (W × ℝ) R[X] where
  read a w := up (D.read a w.1) w.2
  const f := by
    obtain ⟨p,h⟩ := D.const f
    exact ⟨C p,fun a w => (up_C _ _ _).trans (h a w.1)⟩

def scalar (D : Context A W R) (f : A → W → ℝ) :=
  ∃ p, ∀ a w, D.read a w p = f a w

def formula (D : Context A W R) (F : A → W → Prop) :=
  ∃ U : Finset R, ∀ (a) (w v), Agrees U (D.read a w) (D.read a v) → (F a w ↔ F a v)

variable {D : Context A W R} {f g : A → W → ℝ} {F G : A → W → Prop}

theorem scalar_const (D : Context A W R) (f : A → ℝ) :
    D.scalar (fun a _ => f a) := D.const f

theorem scalar_real (D : Context A W R) (r : ℝ) :
    D.scalar (fun _ _ => r) := D.const (fun _ => r)

theorem scalar_line (A : Type*) : (line A).scalar (fun _ t => t) :=
  ⟨X,fun _ _ => up_X _ _⟩

theorem last (D : Context A W R) : D.next.scalar (fun _ w => w.2) :=
  ⟨X,fun _ _ => up_X _ _⟩

namespace scalar

theorem lift (p : D.scalar f) : D.next.scalar (fun a w => f a w.1) := by
  obtain ⟨r,h⟩ := p
  exact ⟨C r,fun a w => (up_C _ _ _).trans (h a w.1)⟩

theorem add (p : D.scalar f) (q : D.scalar g) :
    D.scalar (fun a w => f a w + g a w) := by
  obtain ⟨r,h⟩ := p
  obtain ⟨s,t⟩ := q
  exact ⟨r+s,fun a w => by rw [map_add,h,t]⟩

theorem sub (p : D.scalar f) (q : D.scalar g) :
    D.scalar (fun a w => f a w - g a w) := by
  obtain ⟨r,h⟩ := p
  obtain ⟨s,t⟩ := q
  exact ⟨r-s,fun a w => by rw [map_sub,h,t]⟩

theorem mul (p : D.scalar f) (q : D.scalar g) :
    D.scalar (fun a w => f a w * g a w) := by
  obtain ⟨r,h⟩ := p
  obtain ⟨s,t⟩ := q
  exact ⟨r*s,fun a w => by rw [map_mul,h,t]⟩

theorem div (p : D.scalar f) (c : A → ℝ) :
    D.scalar (fun a w => f a w / c a) := by
  simpa only [div_eq_mul_inv] using p.mul (D.scalar_const (fun a => (c a)⁻¹))

theorem neg (p : D.scalar f) : D.scalar (fun a w => -f a w) := by
  obtain ⟨r,h⟩ := p
  exact ⟨-r,fun a w => by rw [map_neg,h]⟩

theorem pow (p : D.scalar f) (n : ℕ) : D.scalar (fun a w => f a w ^ n) := by
  obtain ⟨r,h⟩ := p
  exact ⟨r^n,fun a w => by rw [map_pow,h]⟩

theorem zero (p : D.scalar f) : D.formula (fun a w => f a w = 0) := by
  obtain ⟨r,h⟩ := p
  refine ⟨{r},?_⟩
  intro a w v e
  dsimp only
  rw [← h,← h]
  exact (e _ (Finset.mem_singleton_self _)).zero

theorem pos (p : D.scalar f) : D.formula (fun a w => 0 < f a w) := by
  obtain ⟨r,h⟩ := p
  refine ⟨{r},?_⟩
  intro a w v e
  dsimp only
  rw [← h,← h]
  exact (e _ (Finset.mem_singleton_self _)).pos

theorem eq (p : D.scalar f) (q : D.scalar g) :
    D.formula (fun a w => f a w = g a w) := by
  simpa only [sub_eq_zero] using (p.sub q).zero

theorem lt (p : D.scalar f) (q : D.scalar g) :
    D.formula (fun a w => f a w < g a w) := by
  simpa only [sub_pos] using (q.sub p).pos

theorem le (p : D.scalar f) (q : D.scalar g) :
    D.formula (fun a w => f a w ≤ g a w) := by
  obtain ⟨U,h⟩ := q.lt p
  exact ⟨U,fun a x y c => by simpa only [not_lt] using (h a x y c).not⟩

end scalar
end Context

end Voronoi.RealAlgebra
