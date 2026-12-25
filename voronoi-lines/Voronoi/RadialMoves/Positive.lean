import Voronoi.RadialMoves.Split

/-!
# Local slabs in the common positive direction
-/

namespace Voronoi.RadialMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}

variable {B' : Bool → R3}

variable (p : Moves T V E L Y ε) (r : Pair T E Y ε B') (u : ‖U‖ = 1)
    (q : ∀ a, ε/4 ≤ inner ℝ (B' a) U)
variable (pe : 0 < ε)
include p r u q pe

theorem adjacent (m : e ∈ E) (l : z ∈ E) (eq : V a e = V a z) (lt : i < j)
    (b o : Bool) :
    inner ℝ (contact T i e b) U < inner ℝ (contact T j z o) U := by
  have v := mul_le_mul_of_nonneg_left (r.pos u q l j o) (p.pos _ l j o).le
  have d : step T Y j z o • dir T Y j z o = contact T j z o-Y z :=
    (Frame.dir_eq (p.pos _ l j o)).symm
  rw [← real_inner_smul_left,d,inner_sub_left] at v
  have t := real_inner_le_norm (contact T i e b-Y z) U
  rw [inner_sub_left,u,mul_one] at t
  linarith only [v,t,p.close a _ m _ l eq _ _ lt b o,mul_pos pe (p.pos _ l j o)]

theorem walk (w : Walk V E x k y) (gap : i.val+k < j.val) (b o : Bool) :
    inner ℝ (contact T i x b) U < inner ℝ (contact T j y o) U := by
  induction w generalizing j o with
  | start m =>
    exact adjacent p r u q pe m m (a:=false) rfl (show i < j from gap) b o
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+k+1,lt_trans gap j.isLt⟩
    have low : i.val+k < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    exact (ih low false).trans (adjacent p r u q pe t.last m same high false o)

end
end Voronoi.RadialMoves
