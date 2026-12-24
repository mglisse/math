import Voronoi.Crown.Length

/-!
# A contact test with a specified number of extra observations
-/

namespace Voronoi.Crown

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {d₀ : ℕ} {f g x₀ y₀ : ℕ → ℕ} {V : ℕ → Short.Motion χ} {Z : Short.Angles χ}

open Short

theorem pointwise (M : Motion χ) (Z : Angles χ)
    (d : Spatial.Packing Data (3+1) n)
    (h : ∀ {S : Sample R3 χ} {H : Finset (Edge S)} {K : ℝ} {P : ListData S m K},
      R ≤ K → P.Valid H L → long P H R → Cheap H C)
    (pr : 1 ≤ R) (r : R ≤ K) (q : 24*Z.K ≤ K/16) (l : 25*100 ≤ Z.δ*(K/16))
    (t : 2*R ≤ ContactOrder.scale Z.δ*K)
    {P : ListData S (m+(need M Z + need M Z)) K} (v : P.Valid H L) :
    Cheap H (C + fee M Z (need M Z) L (levels S.n) * (2*(n*2))) := by
  let b := need M Z + need M Z
  have p : 0 < b := Nat.add_pos_left (Nat.succ_pos _) _
  let T := P.pick (ContactOrder.first (le_refl (m+b)))
  let W := P.pick (last (le_refl (m+b)))
  let i : Fin b := ⟨0,p⟩
  let s := ContactOrder.scale Z.δ*W.A.lo i/2
  have ps : 0 < s := half_pos (mul_pos (scale_pos Z.pos) (W.A.lo_pos i))
  have near : W.A.core ≤ s := by
    unfold s
    linarith only [W.A.core_pos,mul_le_mul_of_nonneg_right t W.A.core_pos.le,
      mul_le_mul_of_nonneg_right pr W.A.core_pos.le,
      mul_le_mul_of_nonneg_left (W.A.near i) (scale_pos Z.pos).le]
  have low (j : Fin b) : 2*s ≤ ContactOrder.scale Z.δ*W.A.lo j := by
    unfold s
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply mul_le_mul_of_nonneg_left _ (scale_pos Z.pos).le
    rcases (Fin.mk_le_mk.mpr (Nat.zero_le j.val) : i ≤ j).eq_or_lt with e|e
    · exact (congrArg W.A.lo e).le
    exact (W.A.valid i).trans ((le_mul_of_one_le_left (W.A.hi_pos i).le (pr.trans r)).trans
      (W.A.gaps e))
  refine two_parts (fun e => ∀ k, R*T.A.hi k ≤ T.D e) ?_ ?_
  · exact fun F a b => h r ((v.pick _).sub a) b
  intro F a g
  refine ((v.pick _).sub a).tiny M Z ps d q l le_rfl near low ?_
  intro e he
  obtain ⟨j,x⟩ := not_forall.mp (g _ he)
  have f : K*T.A.hi j ≤ W.A.lo i := P.A.gaps (prior (le_refl (m+b)) j i)
  change T.D e ≤ ContactOrder.scale Z.δ*W.A.lo i/2
  linarith only [lt_of_not_ge x,mul_le_mul_of_nonneg_left f (scale_pos Z.pos).le,
    mul_le_mul_of_nonneg_right t (T.A.hi_pos j).le]

end
end Voronoi.Crown
