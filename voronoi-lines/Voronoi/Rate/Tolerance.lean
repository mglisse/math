import Voronoi.Rate.Grid
import Voronoi.Rate.Precision
import Voronoi.Rate.Shift

/-!
# Uniform estimates for the ratios and meshes on short arcs
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count

variable {N : ℕ → ℕ} {u V v : ℕ → ℝ} {K δ η ξ C : ℝ} {q : ℕ}

theorem width_size : Poly width := Poly.size.add Poly.size

theorem shift_size (l : ℕ) : Poly (fun q => Forward.count q l+1+2) :=
  (((Poly.size.pow 2).mul ((Poly.size.add (Poly.const 2)).pow l)).add (Poly.const 1)).add
    (Poly.const 2)

theorem second_size (j : ℕ) : Poly (fun q => (width q+2)^j) :=
  (width_size.add (Poly.const 2)).pow j

theorem Poly.tallCount (h : Poly N) : Poly (fun q => Tall.count q (N q)) :=
  (h.add (width_size.pow 2)).add (Poly.const 1)

theorem Poly.mixCount (h : Poly N) : Poly (fun q => Mixed.count q (N q)) :=
  (h.add ((Poly.size.pow 2).add (Poly.size.pow 2))).add (Poly.const 1)

theorem Magn.div (g : Magn u) (h : Magn (fun q => (v q)⁻¹)) :
    Magn (fun q => u q/v q) := by simpa only [div_eq_mul_inv] using g.mul h

theorem Magn.room (m : Magn u) (r : Magn v) (d : Magn V) :
    Magn (fun q => Forward.room (u q) (v q) (V q)) :=
  (m.mul r).mul (((Magn.const 2).mul d).mul d)

structure Tolerance (v : ℕ → ℝ) : Prop where
  pos : ∀ q, 0 < v q
  rate : Magn (fun q => (v q)⁻¹)

theorem Tolerance.power {ρ : ℝ} (px : 0 < ξ) (pr : 0 < ρ) (h : Poly N) :
    Tolerance (fun q => ξ*ρ^(N q)) :=
  ⟨fun _ => mul_pos px (pow_pos pr _),Magn.inv_geom _ _ h⟩

namespace Tolerance

variable (h : Tolerance v)
include h

theorem div (hd : 0 < δ) : Tolerance (fun q => v q/δ) :=
  ⟨fun q => div_pos (h.pos q) hd,by simpa only [inv_div] using (Magn.const δ).div h.rate⟩

theorem grid (K : ℝ) :
    ∃ b : ℕ → ℕ, Expo b ∧ ∀ q, ∃ c : R3 → Fin (b q),
    ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → c x = c y → ‖x-y‖ < v q :=
  grids K h.pos h.rate

theorem resolution (K : ℝ) :
    ∃ p : ℕ → ℝ, Magn p ∧ ∀ q, 2 ≤ p q ∧ K*(9/p q) ≤ v q := by
  let p (q) := max 2 (K*9/v q)
  refine ⟨p,(Magn.const 2).max ((Magn.const _).div h.rate),fun q => ?_⟩
  have two : 2 ≤ p q := le_max_left _ _
  refine ⟨two,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < p q),mul_comm (v q)]
  exact (div_le_iff₀ (h.pos q)).mp (le_max_right _ _)

theorem ratios (K : ℝ) :
    ∃ M R : ℕ → ℝ, Magn M ∧ Magn R ∧ ∀ q, Tall.Ratios K (v q) (M q) (R q) := by
  let M (q) := max 2 (1+(1+3*K)/(v q))
  let R (q) := max (200*K^2) (5*K^2/(v q))
  refine ⟨M,R,(Magn.const 2).max ((Magn.const 1).add ((Magn.const _).div h.rate)),
    (Magn.const _).max ((Magn.const _).div h.rate),?_⟩
  intro q
  have px := h.pos q
  refine ⟨px,le_max_left _ _,(div_le_iff₀' px).mp ?_,le_max_left _ _,
    (div_le_iff₀' px).mp (le_max_right _ _)⟩
  exact le_sub_iff_add_le'.mpr (le_max_right _ _)

theorem separation (r : Mixed.Ratios C c η) :
    ∃ R : ℕ → ℝ, Magn R ∧ ∀ q, Mixed.Separation r (v q) (R q) := by
  let R (q) := max 2 (max (2*r.B/(v q)) (r.B/(v q*r.θ^2)))
  have rest : Magn (fun q => (v q*r.θ^2)⁻¹) := by
    simpa only [mul_inv] using h.rate.mul (Magn.const (r.θ^2)⁻¹)
  refine ⟨R,(Magn.const 2).max (((Magn.const _).div h.rate).max
    ((Magn.const _).div rest)),fun q => ?_⟩
  have := r.pt
  have p := h.pos q
  exact ⟨le_max_left _ _,(div_le_iff₀' p).mp ((le_max_left _ _).trans (le_max_right _ _)),
    (div_le_iff₀' (by positivity)).mp ((le_max_right _ _).trans (le_max_right _ _))⟩

end Tolerance


end Voronoi.Rate
