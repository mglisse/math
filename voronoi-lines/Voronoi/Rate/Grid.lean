import Voronoi.Rate.Growth
import Voronoi.Rate.Motion

/-!
# Counting a mesh of exponentially small diameter
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest

variable {K δ : ℝ} {M V : ℕ → ℝ} {b : ℕ → ℕ}

noncomputable def divisions (K δ : ℝ) := ⌈2*K*(4*δ⁻¹)⌉₊+1

theorem scalar_grid (K : ℝ) (p : 0 < δ) :
    ∃ c : ℝ → Fin (divisions K δ),
    ∀ x y, |x| ≤ K → |y| ≤ K → c x = c y → |x-y| < δ/4 := by
  let z (x : ℝ) := (x+K)*(4*δ⁻¹)
  let m := ⌈2*K*(4*δ⁻¹)⌉₊
  let c (x : ℝ) : Fin (m+1) := ⟨min ⌊z x⌋₊ m,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have est (x : ℝ) (h : |x| ≤ K) : (c x).val = ⌊z x⌋₊ ∧ (⌊z x⌋₊:ℝ) ≤ z x := by
    obtain ⟨a,b⟩ := abs_le.mp h
    have low : 0 ≤ x+K := by linarith
    have high : x+K ≤ 2*K := by linarith
    exact ⟨min_eq_left (le_trans (Nat.floor_mono (mul_le_mul_of_nonneg_right high
      (show 0 ≤ 4*δ⁻¹ by positivity))) (Nat.floor_le_ceil _)),
      Nat.floor_le (mul_nonneg low (by positivity))⟩
  refine ⟨c,?_⟩
  intro x y hx hy e
  obtain ⟨a,b⟩ := est x hx
  obtain ⟨d,f⟩ := est y hy
  have eq := a.symm.trans ((congrArg Fin.val e).trans d)
  have w := Nat.lt_floor_add_one (z x)
  have h := Nat.lt_floor_add_one (z y)
  rw [eq] at b w
  have v : |z x-z y| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have ident : z x-z y = (x-y)/(δ/4) := by unfold z; field_simp; ring
  rw [ident,abs_div,abs_of_pos (by positivity : 0 < δ/4),
    div_lt_iff₀ (by positivity),one_mul] at v
  exact v

theorem grid (K : ℝ) (p : 0 < δ) :
    ∃ c : R3 → Fin ((divisions K δ)^3),
    ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → c x = c y → ‖x-y‖ < δ := by
  obtain ⟨d,h⟩ := scalar_grid K p
  let g (x : R3) (i) := d (inner ℝ x (Forward.axis i))
  have card : Fintype.card (Fin 3 → Fin (divisions K δ)) ≤ (divisions K δ)^3 := by simp
  obtain ⟨c,w⟩ := shrink_code g card
  refine ⟨c,?_⟩
  intro x y hx hy e
  have bd (X : R3) (t : ‖X‖ ≤ K) (i) : |inner ℝ X (Forward.axis i)| ≤ K :=
    (abs_real_inner_le_norm _ _).trans (by rw [Forward.norm_axis,mul_one]; exact t)
  have le (i) : |inner ℝ (x-y) (Forward.axis i)| < δ/4 := by
    rw [inner_sub_left]
    exact h _ _ (bd _ hx _) (bd _ hy _) (congrFun (w x y e) i)
  exact (Forward.f.norm_bound _).trans_lt ((add_lt_add
    (add_lt_add (le 0) (le 1)) (le 2)).trans (by linarith))

theorem grid_size (K : ℝ) (h : Magn (fun q => (V q)⁻¹)) :
    Expo (fun q => (divisions K (V q))^3) :=
  ((((Magn.const (2*K)).mul ((Magn.const 4).mul h)).ceil).add (Expo.const 1)).fixed_pow 3

theorem grids (K : ℝ) (p : ∀ q, 0 < V q) (h : Magn (fun q => (V q)⁻¹)) :
    ∃ b : ℕ → ℕ, Expo b ∧ ∀ q, ∃ c : R3 → Fin (b q),
    ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → c x = c y → ‖x-y‖ < V q :=
  ⟨_,grid_size K h,fun q => grid K (p q)⟩

theorem price {m : ℕ → ℕ} (size : Expo b) (length : Poly m) :
    Expo (fun q => Series.price (Fin (b q) × Fin (b q) × Fin (b q)) (m q)) := by
  simp only [Series.price,Fintype.card_prod,Fintype.card_fin,mul_one]
  exact (Expo.const 16).mul ((size.mul (size.mul size)).pow length)


end Voronoi.Rate
