import Voronoi.Departure.Ordered
import Voronoi.Axial.OneFrame

/-!
# Choosing tolerances and separating the angular intervals
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}

structure Gauge where
  ε : ℝ
  D : ℝ
  K : ℝ
  pos : 0 < ε
  small : 1000000000000000000000000000000*ε ≤ accuracy
  long : 80000 ≤ D
  wide : (patternFormat.m:ℝ)*patternFormat.m < D
  short : D*ε ≤ 1
  room : 3200*D ≤ K
  tilt : 64 ≤ ε*K

theorem gauge : Nonempty Gauge := by
  let D := (patternFormat.m:ℝ)*patternFormat.m+80000
  have large : 80000 ≤ D := le_add_of_nonneg_left (mul_self_nonneg _)
  have pd : 0 < D := by linarith only [large]
  let ε := min (accuracy/1000000000000000000000000000000) (1/D)
  have pe : 0 < ε := lt_min (by have := accurate; positivity) (by positivity)
  let K := max (3200*D) (64/ε)
  refine ⟨ε,D,K,pe,?_,large,?_,?_,le_max_left ..,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num)).mp (min_le_left _ _)
  · unfold D
    linarith
  · rw [mul_comm]
    exact (le_div_iff₀ pd).mp (min_le_right _ _)
  · rw [mul_comm]
    exact (div_le_iff₀ pe).mp (le_max_right ..)

variable {C : Gauge}

theorem Gauge.tiny (C : Gauge) : C.ε ≤ 1/100 := by
  have a := Departure.tiny
  unfold tol at a
  linarith only [C.small,a]

theorem Gauge.axis (C : Gauge) : 16*C.ε ≤ accuracy := by linarith only [C.small,C.pos]
theorem Gauge.le (C : Gauge) : C.ε ≤ accuracy := by linarith only [C.axis,C.pos]
theorem Gauge.large (C : Gauge) : 2 ≤ C.K := by linarith only [C.room,C.long]

structure Bands (C : Gauge) (l₀ z₀ : Fin n → ℝ) : Prop where
  pos : ∀ k, 0 < l₀ k
  valid : ∀ k, l₀ k ≤ z₀ k
  cap : ∀ k, z₀ k ≤ C.ε
  gap : ∀ ⦃k j⦄, k < j → C.K*z₀ k ≤ l₀ j

namespace Bands
variable (I : Bands C l₀ z₀)
include I

theorem sub (e : Fin m ↪o Fin n) : Bands C (l₀ ∘ e) (z₀ ∘ e) :=
  ⟨fun _ => I.pos _,fun _ => I.valid _,fun _ => I.cap _,
    fun _ _ lt => I.gap (e.strictMono lt)⟩

theorem high (u : Fin n) : C.D*z₀ u ≤ 1 :=
  (mul_le_mul_of_nonneg_left (I.cap u) (by linarith only [C.long])).trans C.short

theorem first (h : u < v) : 2*z₀ u ≤ C.ε*(l₀ v/32) := by
  linarith only [mul_le_mul_of_nonneg_right C.tilt ((I.pos u).trans_le (I.valid u)).le,
    mul_le_mul_of_nonneg_left (I.gap h) C.pos.le]

theorem room (u : Fin n) : 80000*(l₀ u/32) ≤ C.D*z₀ u := by
  linarith only [mul_le_mul_of_nonneg_right C.long ((I.pos u).trans_le (I.valid u)).le,
    I.valid u,I.pos u]

theorem spans : Angular.Spans (fun k => l₀ k/32) (fun k => C.D*z₀ k) patternFormat.m := by
  refine ⟨fun _ => div_pos (I.pos _) (by norm_num),?_,?_,?_,?_⟩
  · intro k
    linarith only [I.valid k,I.cap k,C.tiny]
  · intro k
    linarith only [mul_lt_mul_of_pos_right C.wide (I.pos k),
      mul_le_mul_of_nonneg_left (I.valid k) (by linarith only [C.long] : 0 ≤ C.D),
      mul_pos (show 0 < C.D by linarith only [C.long]) (I.pos k)]
  · intro k
    linarith only [mul_le_mul_of_nonneg_right C.long ((I.pos k).trans_le (I.valid k)).le,
      I.valid k,I.pos k]
  · intro i j w
    linarith only [I.gap w,mul_le_mul_of_nonneg_right C.room ((I.pos i).trans_le (I.valid i)).le]

end Bands

end
end Voronoi.Departure
