import Voronoi.ContactOrder.Count
import Voronoi.ContactOrder.Short
import Voronoi.LinearSlice.Motion
import Voronoi.AngularScale.Angles

/-!
# Reducing the full graph test to long initial chords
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

open Short

def long (P : ListData S b K) (H : Finset (Edge S)) (R : ℝ) :=
  ∀ e ∈ H, ∀ k, R*P.A.hi k ≤ P.D e

def LongTest (χ : Option ℕ := none) :=
  ∀ L : ℕ, ∃ (m C : ℕ) (R : ℝ), 0 < m ∧ 1 ≤ R ∧
    ∀ {S : Sample R3 χ} {H : Finset (Edge S)} {K : ℝ} {P : ListData S m K},
      R ≤ K → P.Valid H L → long P H R → Cheap H C

theorem gaps (Z : Angles χ) (R : ℝ) :
    ∃ K : ℝ, R ≤ K ∧ 24*Z.K ≤ K/16 ∧ 25*100 ≤ Z.δ*(K/16) ∧
      2*R ≤ scale Z.δ*K := by
  let K := max (max R (16*(24*Z.K))) (max (40000/Z.δ) (2*R/scale Z.δ))
  have p := scale_pos Z.pos
  have t : max R (16*(24*Z.K)) ≤ K := le_max_left _ _
  have u : max (40000/Z.δ) (2*R/scale Z.δ) ≤ K := le_max_right _ _
  obtain ⟨i,j⟩ := max_le_iff.mp t
  obtain ⟨l,r⟩ := max_le_iff.mp u
  exact ⟨K,i,by linarith only [j],by linarith only [(div_le_iff₀ Z.pos).mp l],
    by linarith only [(div_le_iff₀ p).mp r]⟩

theorem LongTest.test_with (g : LongTest χ) (M : Motion χ) (Z : Angles χ)
    {B : (ℕ → ℕ) → Prop}
    (valid : ∀ C n L, B (fun h => C + fee M Z (need M Z) L h * (2*(n*2)))) : Test χ B := by
  obtain ⟨n,d⟩ := Spatial.packing Data (3+1)
  intro L
  obtain ⟨m,C,R,pm,pr,h⟩ := g L
  obtain ⟨K,r,q,l,t⟩ := gaps Z R
  let b := need M Z + need M Z
  have p : 0 < b := Nat.add_pos_left (Nat.succ_pos _) _
  have slow := valid C n L
  refine ⟨m+b,K,_,Nat.add_pos_left pm _,pr.trans r,slow,?_⟩
  intro S H P v
  let T := P.pick (first (le_refl (m+b)))
  let W := P.pick (last (le_refl (m+b)))
  let i : Fin b := ⟨0,p⟩
  let s := scale Z.δ*W.A.lo i/2
  have ps : 0 < s := half_pos (mul_pos (scale_pos Z.pos) (W.A.lo_pos i))
  have near : W.A.core ≤ s := by
    unfold s
    linarith only [W.A.core_pos,mul_le_mul_of_nonneg_right t W.A.core_pos.le,
      mul_le_mul_of_nonneg_right pr W.A.core_pos.le,
      mul_le_mul_of_nonneg_left (W.A.near i) (scale_pos Z.pos).le]
  have low (j : Fin b) : 2*s ≤ scale Z.δ*W.A.lo j := by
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
  change T.D e ≤ scale Z.δ*W.A.lo i/2
  linarith only [lt_of_not_ge x,mul_le_mul_of_nonneg_left f (scale_pos Z.pos).le,
    mul_le_mul_of_nonneg_right t (T.A.hi_pos j).le]

theorem LongTest.test (g : LongTest χ) (M : Motion χ) (Z : Angles χ) : Test χ :=
  g.test_with M Z (fun C n L =>
    (Slow.const C).add ((fee_slow M Z (need M Z) L).mul (Slow.const (2*(n*2)))))

end
end Voronoi.ContactOrder
