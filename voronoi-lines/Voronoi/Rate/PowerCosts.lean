import Voronoi.Rate.Factor

/-!
# Balancing the exponents and bounding the coefficient
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count
open scoped Classical

variable {q l b j : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C η δ M R : ℝ} {D : ℕ → ℕ}

open Exponent.Budget

variable {b h r m A : ℕ → ℕ} {u V : ℕ → ℝ}

noncomputable def loss (q : ℕ) := 18/(q:ℝ)
noncomputable def tiny (q r : ℕ) := loss q/3/((r:ℝ)+1)

theorem loss_pos (pq : 0 < q) : 0 < loss q := by unfold loss; positivity

theorem large (q : ℕ) : 6/(q:ℝ) ≤ loss q/3 := by unfold loss; exact le_of_eq (by ring)

theorem tiny_pos (pq : 0 < q) (r : ℕ) : 0 < tiny q r := by unfold tiny loss; positivity

theorem small (q r : ℕ) : tiny q r * ((r:ℝ)+1) ≤ loss q/3 :=
  (div_mul_cancel₀ _ (by positivity)).le

theorem Poly.depth (p : Poly r) : Poly (fun q => Budget.depth (tiny q (r q))) := by
  refine (((Poly.const 4).mul Poly.var).mul (p.add (Poly.const 1))).mono ?_
  intro q
  refine Nat.ceil_le.mpr ?_
  push_cast
  unfold tiny loss
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  have z : 0 ≤ (q:ℝ) * ((r q:ℝ)+1) := by positivity
  linarith only [z]

theorem loss_reciprocal : Magn (fun q => (loss q)⁻¹) := by
  simpa only [loss,inv_div] using Poly.var.expo.real.div_const 18

theorem Magn.logFactor (e : Magn (fun q => (V q)⁻¹)) (p : Poly m) :
    Magn (fun q => Rate.logFactor (V q) (m q)) := by
  have v := ((Magn.const 1).add ((p.expo.real.add (Magn.const 1)).mul e)).pow p
  simp only [Rate.logFactor,one_div,inv_div]
  simpa only [div_eq_mul_inv] using v

theorem scale_size (p : Poly h) (e : Expo A) (D : ℕ) :
    Magn (fun q => scale (h q) (A q) D) :=
  (((Magn.const 256).add (p.expo.real.add (Magn.const 1))).add (Magn.const _)).add
    (e.real.mul (Magn.const _))

theorem charge_size (e : Magn u) (ph : Poly h) (pr : Poly r) :
    Magn (fun q => charge (loss q) (u q) (h q) (r q)) := by
  have lh := ph.add (Poly.const 5)
  have pay : Magn (fun q => (loss q/3)⁻¹) := by
    simpa only [inv_div] using (Magn.const 3).div loss_reciprocal
  exact (((e.pow lh).mul (e.pow (pr.add (Poly.const 1)))).mul (Magn.const _)).mul
    (pay.logFactor ((Poly.const 1).mul lh))

theorem cost_size (pb : Poly b) (e : Expo A) (H D : ℕ) :
    Magn (fun q => let d := depth (tiny q (b q+1))
      let h := H*(d+1)
      let a := 2^d*A q
      charge (loss q) (scale h a D) h (b q+1)) := by
  have r := pb.add (Poly.const 1)
  have h := (Poly.const H).mul (r.depth.add (Poly.const 1))
  have a := ((Expo.const 2).pow r.depth).mul e
  exact charge_size (scale_size h a D) h r

end Voronoi.Rate
