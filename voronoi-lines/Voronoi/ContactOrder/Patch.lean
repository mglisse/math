import Voronoi.ContactOrder.Centers

/-!
# One chart with close core contacts and centers
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}

structure Patch (P : ListData S b K) (H : Finset (Edge S)) (L : ℕ) (η : ℝ)
    (B : Scale R3) (δ : ℝ) : Prop extends Narrow P H L η B where
  cap : 1000*δ ≤ 1
  room : 2000*η ≤ δ
  width : 8 ≤ (1000*δ)^2*(K/3000)
  contacts : ∀ a, ∀ e ∈ H, ∀ w ∈ H, ‖P.Q w a-P.Q e a‖ ≤ δ*B.D
  centers : ∀ e ∈ H, ∀ w ∈ H, ‖S.Y B (P.base w)-S.Y B (P.base e)‖ ≤ 40*P.A.core/B.D

def rings (P : ListData S b K) (B : Scale R3) (p : 0 < K) : Annuli b (K/3000) where
  core := 40*P.A.core/B.D
  lo k := P.A.lo k/(45*B.D)
  hi k := 51*P.A.hi k/B.D
  core_pos := by have := B.pos; have := P.A.core_pos; positivity
  lo_pos k := by have := B.pos; have := P.A.lo_pos k; positivity
  valid k := by
    rw [div_le_div_iff₀ (by have := B.pos; positivity) B.pos]
    linarith only [mul_le_mul_of_nonneg_right (P.A.valid k) B.pos.le,
      mul_pos (P.A.hi_pos k) B.pos]
  near k := by
    rw [← mul_div_assoc,div_le_div_iff₀ B.pos (by have := B.pos; positivity)]
    linarith only [mul_le_mul_of_nonneg_right (P.A.near k) B.pos.le,
      mul_pos (mul_pos p P.A.core_pos) B.pos]
  gaps := by
    intro k j lt
    rw [← mul_div_assoc,div_le_div_iff₀ B.pos (by have := B.pos; positivity)]
    linarith only [mul_le_mul_of_nonneg_right (P.A.gaps lt) B.pos.le,
      mul_pos (mul_pos p (P.A.hi_pos k)) B.pos]

namespace Patch
variable (u : Patch P H L η B δ)
include u

theorem sub (d : F ⊆ H) : Patch P F L η B δ :=
  ⟨u.toNarrow.sub d,u.cap,u.room,u.width,fun a _ h _ g => u.contacts a _ (d h) _ (d g),
    fun _ h _ g => u.centers _ (d h) _ (d g)⟩

theorem pick {n : ℕ} (p : 0 < n) (f : Fin n ↪o Fin b) : Patch (P.pick f) H L η B δ :=
  ⟨u.toNarrow.pick p f,u.cap,u.room,u.width,u.contacts,u.centers⟩

theorem posδ : 0 < δ := by linarith only [u.good,u.room]
theorem posK : 0 < K := by
  have t := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) u.width) (sq_nonneg _)
  linarith only [t]

theorem maximum (v : e ∈ H) (k) : 51*P.A.hi k/B.D ≤ δ := by
  rw [div_le_iff₀ B.pos]
  linarith only [u.long _ v k,mul_le_mul_of_nonneg_left (u.high _ v) u.good.le,
    mul_le_mul_of_nonneg_right u.room B.pos.le,mul_pos u.good B.pos]

theorem fine (v : e ∈ H) : Local.Fine (rings P B u.posK) (1000*δ) :=
  ⟨u.width,fun k => by
    change 2*(51*P.A.hi k/B.D) ≤ 1000*δ
    linarith only [u.maximum v k,u.posδ]⟩

theorem core_size (v : e ∈ H) : 40*P.A.core/B.D ≤ δ := by
  rw [div_le_iff₀ B.pos]
  linarith only [u.inside v,mul_le_mul_of_nonneg_left (u.high _ v) u.good.le,
    mul_le_mul_of_nonneg_right u.room B.pos.le,mul_pos u.good B.pos]

theorem relative (v : e ∈ H) (k) :
    40*P.A.core/B.D ≤ δ * ‖S.Y B (P.next e k)-S.Y B (P.base e)‖ := by
  have l := (div_le_iff₀ (by have := B.pos; positivity)).mp (u.length_bounds v k).1
  rw [div_le_iff₀ B.pos]
  linarith only [u.gap k,mul_le_mul_of_nonneg_left l u.good.le,
    mul_le_mul_of_nonneg_right u.room (mul_nonneg
      (norm_nonneg (S.Y B (P.next e k)-S.Y B (P.base e))) B.pos.le),
    mul_pos u.good (P.A.lo_pos k)]

end Patch

end
end Voronoi.ContactOrder
