import Voronoi.OpposedRows.Pole

/-!
# Center heights track radii in the fixed box
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

theorem High.low (p : High S U D) (u : ‖N‖ = 1) (m : I ∈ S.M) (h : l ∈ I) :
    inner ℝ (S.Q I l) N < 202*D := by
  have t := real_inner_le_norm (S.Q I l) N
  rw [u,mul_one] at t
  linarith only [t,p.box _ m _ h,p.pos]

theorem High.level (p : High S U D) (u : ‖N‖ = 1) (pole : Pole S N)
    (m : I ∈ S.M) (h : l ∈ I) :
    S.r I/8 < inner ℝ (S.X I) N ∧ inner ℝ (S.X I) N < 2*S.r I := by
  have z := (abs_real_inner_le_norm (S.Q I l) N).trans
    (mul_le_mul (p.box _ m _ h) u.le (norm_nonneg _) (by linarith only [p.pos]))
  have t := real_inner_le_norm (normal S I l) N
  rw [u,norm_normal m h,one_mul] at t
  rw [center m l,inner_add_left,real_inner_smul_left]
  have r := (S.positive_r _ m).le
  constructor
  · linarith only [(abs_le.mp z).1,p.large _ m,p.pos,mul_le_mul_of_nonneg_left (pole _ m _ h) r]
  · linarith only [(abs_le.mp z).2,p.large _ m,p.pos,mul_le_mul_of_nonneg_left t r]

theorem High.above (p : High S U D) (u : ‖N‖ = 1) (pole : Pole S N)
    (m : I ∈ S.M) (h : l ∈ I) : 202*D < inner ℝ (S.X I) N := by
  linarith only [(p.level u pole m h).1,p.large _ m,p.pos]

theorem High.rise (p : High S U D) (u : ‖N‖ = 1) (pole : Pole S N)
    (m : I ∈ S.M) (h : l ∈ I) (m' : I' ∈ S.M) (h' : l' ∈ I') (gap : 16*S.r I ≤ S.r I') :
    inner ℝ (S.X I) N < inner ℝ (S.X I') N := by
  linarith only [(p.level u pole m h).2,(p.level u pole m' h').1,gap]

end
end Voronoi.OpposedRows
