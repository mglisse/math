import Voronoi.Arbitrary.Reduction

/-!
# Paying for all finite losses from an arbitrarily small exponent
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open Exponent.Count

/-- A power bound on generic diagrams gives one coefficient of the
square for every sample size up to n. -/
theorem generic_costs {ε C : ℝ} (p : 0 < ε) (c : 0 < C)
    (g : ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
      ∀ (L : α → Site R3), Generic L → (features L).Finite ∧
        ((features L).ncard:ℝ) ≤ C*(Fintype.card α:ℝ)^((2:ℝ)+ε)) :
    ∀ n d : ℕ, C*(n:ℝ)^ε ≤ d → GenericCost n d := by
  intro n d budget α _ h l L a
  have b := (g h L a).2
  have r : 0 < (Fintype.card α:ℝ) := by exact_mod_cast h
  have e := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr l) p.le
  rw [card_features,Real.rpow_add r,Real.rpow_two] at b
  have u := (mul_le_mul_of_nonneg_left e c.le).trans budget
  have w : (Fintype.card (Cell L):ℝ) ≤ d * (Fintype.card α:ℝ)^2 := by
    refine b.trans ?_
    rw [mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right u (sq_nonneg _)
  exact_mod_cast w

theorem log_costs {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (Budget.levels n:ℝ) ≤ C*(n:ℝ)^ε := by
  obtain ⟨C,c,g⟩ := logs p 1
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(1+4/Real.log 2)*C,by positivity,?_⟩
  intro n h
  have a := g n (by exact_mod_cast h)
  rw [pow_one] at a
  rw [mul_assoc]
  exact (Budget.levels_bound h).trans (mul_le_mul_of_nonneg_left a (by positivity))

/-- Combine a bound on all smaller generic diagrams with the single
multiplicative logarithm in the transfer. -/
theorem budget_product {ε A B : ℝ} (p : 0 < ε) (a : 0 < A) (hn : 1 ≤ n)
    (generic : ∀ G : ℕ, A*(n:ℝ)^ε ≤ G → GenericCost n G)
    (log : (Budget.levels n:ℝ) ≤ B*(n:ℝ)^ε) :
    ∃ G : ℕ, 1 ≤ G ∧ GenericCost n G ∧
      (transferCost n G:ℝ) ≤ (B*(A+1))*(n:ℝ)^((2:ℝ)+(ε+ε)) := by
  let G := ⌈A*(n:ℝ)^ε⌉₊
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have gp : 0 < G := Nat.ceil_pos.mpr (by positivity)
  have l : Nat.log 2 n + 1 ≤ Budget.levels n := Nat.succ_le_succ (Nat.log_mono_right
    (by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 4)))
  have lg := (Nat.cast_le.mpr l).trans log
  refine ⟨G,gp,generic G (Nat.le_ceil _),?_⟩
  have u : (G:ℝ) ≤ (A+1)*(n:ℝ)^ε := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*(n:ℝ)^ε)).le.trans ?_
    rw [add_mul,one_mul]
    exact add_le_add_right (Real.one_le_rpow (by exact_mod_cast hn) p.le) _
  unfold transferCost
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ (B*(n:ℝ)^ε)*((A+1)*(n:ℝ)^ε*(n:ℝ)^2) := mul_le_mul lg
      (mul_le_mul_of_nonneg_right u (sq_nonneg _)) (by positivity)
      ((Nat.cast_nonneg _).trans lg)
    _ = _ := by rw [Real.rpow_add pos,Real.rpow_add pos,Real.rpow_two]; ring

theorem transfer_growth {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ G : ℕ, 1 ≤ G ∧ GenericCost n G ∧
        (transferCost n G:ℝ) ≤ C*(n:ℝ)^((2:ℝ)+ε) := by
  obtain ⟨A,a,g⟩ := generic_upper (show 0 < ε/2 by positivity)
  obtain ⟨B,h,log⟩ := log_costs (show 0 < ε/2 by positivity)
  refine ⟨B*(A+1),by positivity,?_⟩
  intro n hn
  simpa only [add_halves] using budget_product (show 0 < ε/2 by positivity)
    a hn (generic_costs (by positivity : 0 < ε/2) a g n) (log n hn)

end Voronoi.Arbitrary
