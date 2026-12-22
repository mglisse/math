import Voronoi.Banded.Outer

/-!
# The interval straddling the change of scale costs only one step
-/

namespace Voronoi.Banded

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {g : Finset S.label → ℕ} {scale : ℕ → ℝ}

namespace Plan.Trial
variable {p : Plan S}

def extra (m : ℕ) := Fintype.card Bool * m + 1

def cost (L C h n m : ℕ) := h * (2*1) +
  L*C*(2*(Fintype.card Bool)^extra m)*(2*(n*2))

theorem divide_graph (B : p.Trial R H (b+1+extra m) (16*K))
    (u : 1 ≤ K) (w : p.Wide R) (c : Copies H L) (pack : Spatial.Packing ℝ (2+1) n)
    (test : ∀ F ⊆ H, Many (F.image labels) (contract p.group (occurrences S.M)) m → Cheap F (L*C))
    (local_test : ∀ {i : ℕ} {F : Finset (Edge S)} {P : ListData (p.block i) b K},
      P.Valid F L → Cheap F h) :
    Cheap H (cost L C h n m) := by
  let j : Fin (b+1+extra m) := ⟨b,by omega⟩
  have high : 16 ≤ 16*K := by linarith only [u]
  have two : 2*B.A.core ≤ B.A.hi j := by
    linarith only [B.A.core_pos,B.A.near j,B.A.valid j,
      mul_le_mul_of_nonneg_right high B.A.core_pos.le]
  rcases lt_or_ge (2*B.A.hi j) R with low|big
  · let f : Fin b → Fin (b+1+extra m) := fun i => ⟨i.val,by omega⟩
    let T := B.select f (fun _ _ l => l) le_rfl
    have ok (i) : 2*T.A.hi i < R := by
      change 2*B.A.hi (f i) < R
      have l : f i < j := i.isLt
      linarith only [low,B.A.gaps l,B.A.valid j,B.A.hi_pos (f i),
        mul_le_mul_of_nonneg_right high (B.A.hi_pos (f i)).le]
    have t : 2*T.A.core < R := by
      change 2*B.A.core < R
      linarith only [two,low,B.A.core_pos]
    exact fun x => (T.inner u w ok t c local_test x).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  let f : Fin (extra m) → Fin (b+1+extra m) := fun i => ⟨b+1+i.val,by omega⟩
  let T := B.select f (fun _ _ l => Nat.add_lt_add_left l _) le_rfl
  have ok (i) : R ≤ T.A.lo i := by
    change R ≤ B.A.lo (f i)
    have l : j < f i := by change b < b+1+i.val; omega
    linarith only [big,B.A.gaps l,B.A.hi_pos j,mul_le_mul_of_nonneg_right high (B.A.hi_pos j).le]
  exact fun x => (T.outer_graph high w ok pack (Nat.lt_succ_self _) test x).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem divide (B : p.Trial R H (b+1+extra m) (16*K))
    (u : 1 ≤ K) (w : p.Wide R) (c : Copies H L) (pack : Spatial.Packing ℝ (2+1) n)
    (test : Limit univ (contract p.group (occurrences S.M)) m C)
    (local_test : ∀ {i : ℕ} {F : Finset (Edge S)} {P : ListData (p.block i) b K},
      P.Valid F L → Cheap F h) :
    Cheap H (cost L C h n m) := by
  refine B.divide_graph u w c pack ?_ local_test
  intro F s a
  apply projected (fewer c s)
  convert test _ (subset_univ _) a using 1
  congr 1
  exact Subsingleton.elim _ _

end Plan.Trial

end
end Voronoi.Banded
