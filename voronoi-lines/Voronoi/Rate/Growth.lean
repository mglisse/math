import Voronoi.Rate.Guard

/-!
# Polynomial and exponential dependence on the graph parameter
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


variable {f g h : ℕ → ℕ} {u v : ℕ → ℝ}

def Poly (f : ℕ → ℕ) := ∃ k : ℕ, ∀ q, f q ≤ (q+2)^k

def Expo (f : ℕ → ℕ) := ∃ a : ℕ → ℕ, Poly a ∧ ∀ q, f q ≤ 2^(a q)

def Magn (u : ℕ → ℝ) := ∃ a : ℕ → ℕ, Poly a ∧ ∀ q, |u q| ≤ (2:ℝ)^(a q)

namespace Poly

theorem mono (hf : Poly f) (h : ∀ q, g q ≤ f q) : Poly g := by
  obtain ⟨k,b⟩ := hf
  exact ⟨k,fun q => (h q).trans (b q)⟩

theorem const (a : ℕ) : Poly (fun _ => a) := ⟨a,fun _ => power_const _ (by omega)⟩

theorem var : Poly (fun q => q) := ⟨1,by simp⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun q => f q * g q) := by
  obtain ⟨i,u⟩ := hf
  obtain ⟨j,v⟩ := hg
  exact ⟨i+j,fun q => by rw [pow_add]; exact Nat.mul_le_mul (u q) (v q)⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun q => f q + g q) := by
  obtain ⟨i,u⟩ := hf
  obtain ⟨j,v⟩ := hg
  refine ⟨i+j+1,fun q => ?_⟩
  have a := (u q).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right i j))
  have b := (v q).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left j i))
  rw [pow_succ]
  exact (by omega : f q + g q ≤ (q+2)^(i+j)*2).trans (Nat.mul_le_mul_left _ (by omega))

theorem max (hf : Poly f) (hg : Poly g) : Poly (fun q => Max.max (f q) (g q)) :=
  (hf.add hg).mono fun _ => by omega

theorem pow (hf : Poly f) (k : ℕ) : Poly (fun q => f q^k) := by
  obtain ⟨i,u⟩ := hf
  exact ⟨i*k,fun q => by rw [pow_mul]; exact Nat.pow_le_pow_left (u q) _⟩

theorem expo (hf : Poly f) : Expo f := ⟨f,hf,fun _ => power_const _ le_rfl⟩

theorem size : Poly (fun q => 9*q+6) := ((const 9).mul var).add (const 6)

end Poly

namespace Expo

theorem mono (hf : Expo f) (h : ∀ q, g q ≤ f q) : Expo g := by
  obtain ⟨k,b,p⟩ := hf
  exact ⟨k,b,fun q => (h q).trans (p q)⟩

theorem const (a : ℕ) : Expo (fun _ => a) := (Poly.const a).expo

theorem mul (hf : Expo f) (hg : Expo g) : Expo (fun q => f q * g q) := by
  obtain ⟨i,a,u⟩ := hf
  obtain ⟨j,b,v⟩ := hg
  exact ⟨_,a.add b,fun q => by dsimp; rw [pow_add]; exact Nat.mul_le_mul (u q) (v q)⟩

theorem add (hf : Expo f) (hg : Expo g) : Expo (fun q => f q + g q) := by
  obtain ⟨i,a,u⟩ := hf
  obtain ⟨j,b,v⟩ := hg
  refine ⟨_,(a.add b).add (Poly.const 1),fun q => ?_⟩
  have s := (u q).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right (i q) (j q)))
  have t := (v q).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left (j q) (i q)))
  dsimp only
  rw [pow_succ]
  omega

theorem max (hf : Expo f) (hg : Expo g) : Expo (fun q => Max.max (f q) (g q)) :=
  (hf.add hg).mono fun _ => by omega

theorem pow (hf : Expo f) (hg : Poly g) : Expo (fun q => f q^(g q)) := by
  obtain ⟨i,a,u⟩ := hf
  exact ⟨_,a.mul hg,fun q => by dsimp; rw [pow_mul]; exact Nat.pow_le_pow_left (u q) _⟩

theorem fixed_pow (hf : Expo f) (k : ℕ) : Expo (fun q => f q^k) := hf.pow (Poly.const k)

theorem real (hf : Expo f) : Magn (fun q => (f q:ℝ)) := by
  obtain ⟨i,a,u⟩ := hf
  refine ⟨i,a,fun q => ?_⟩
  rw [Nat.abs_cast]
  exact_mod_cast u q

end Expo



namespace Magn

theorem mono (hu : Magn u) (h : ∀ q, |v q| ≤ |u q|) : Magn v := by
  obtain ⟨k,b,p⟩ := hu
  exact ⟨k,b,fun q => (h q).trans (p q)⟩

theorem const (a : ℝ) : Magn (fun _ => a) := by
  obtain ⟨k,h⟩ := constant_power |a|
  exact ⟨_,Poly.const k,fun _ => h _ le_rfl⟩

theorem mul (hu : Magn u) (hv : Magn v) : Magn (fun q => u q * v q) := by
  obtain ⟨i,a,r⟩ := hu
  obtain ⟨j,b,s⟩ := hv
  refine ⟨_,a.add b,fun q => ?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul (r q) (s q) (abs_nonneg _) (by positivity)

theorem add (hu : Magn u) (hv : Magn v) : Magn (fun q => u q + v q) := by
  obtain ⟨i,a,r⟩ := hu
  obtain ⟨j,b,s⟩ := hv
  refine ⟨_,(a.add b).add (Poly.const 1),fun q => ?_⟩
  have x := (r q).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right (i q) (j q)))
  have y := (s q).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left (j q) (i q)))
  rw [pow_succ]
  exact (abs_add_le _ _).trans (by linarith only [x,y])

theorem max (hu : Magn u) (hv : Magn v) : Magn (fun q => Max.max (u q) (v q)) := by
  obtain ⟨i,a,r⟩ := hu
  obtain ⟨j,b,s⟩ := hv
  refine ⟨_,a.add b,fun q => ?_⟩
  dsimp only
  rcases le_total (u q) (v q) with h|h
  · rw [max_eq_right h]
    exact (s q).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left (j q) (i q)))
  · rw [max_eq_left h]
    exact (r q).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right (i q) (j q)))

theorem pow (hu : Magn u) (hg : Poly g) : Magn (fun q => u q^(g q)) := by
  obtain ⟨i,a,r⟩ := hu
  exact ⟨_,a.mul hg,fun q => by rw [abs_pow,pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (r q) _⟩

theorem fixed_pow (hu : Magn u) (k : ℕ) : Magn (fun q => u q^k) := hu.pow (Poly.const k)

theorem div_const (hu : Magn u) (c : ℝ) : Magn (fun q => u q/c) := by
  simpa only [div_eq_mul_inv] using hu.mul (const c⁻¹)

theorem inv_geom (ξ ρ : ℝ) (hf : Poly f) : Magn (fun q => (ξ*ρ^f q)⁻¹) := by
  simpa only [mul_inv,inv_pow] using (const ξ⁻¹).mul ((const ρ⁻¹).pow hf)

theorem ceil (hu : Magn u) : Expo (fun q => ⌈u q⌉₊) := by
  obtain ⟨a,p,h⟩ := hu
  refine ⟨a,p,fun q => Nat.ceil_le.mpr ?_⟩
  exact_mod_cast (le_abs_self _).trans (h q)

theorem majorant (hu : Magn u) :
    ∃ a : ℕ → ℕ, Poly a ∧ ∀ q, u q ≤ (2:ℝ)^(a q) := by
  obtain ⟨a,p,h⟩ := hu
  exact ⟨a,p,fun q => (le_abs_self _).trans (h q)⟩

end Magn


end Voronoi.Rate
