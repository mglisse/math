import Voronoi.Short.Resources

/-!
# Amplifying the diameter gap by skipping a block
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

/-- Retain alternate blocks. One intervening record amplifies the
diameter gap, so that either kind of comparison can be used without
a further logarithmic partition. -/
theorem flags (V : Motion χ) (P : Angles χ) {f : Finset S.label → ℝ} {s : ℝ}
    {dir : Bool} {F : S.label → S.label → Prop}
    (A : Series S f (2*Flags.count n m) K)
    (d : Flags.Data S f (P.atQ q) K R s N dir F)
    (tiny : s ≤ 1) (many : V.need ≤ n)
    (pk : 0 < k) (size : P.b*k ≤ m) (large : P.K ≤ R^k) :
    Sparse univ (fun x y => F x y ∧ A.record x y) q
      (Flags.price (V.test 0) n m (P.labels (levels S.n)) (levels S.n)) := by
  let pick : Fin (Flags.count n m) → Fin (2*Flags.count n m) :=
    fun t => ⟨2*t.val,by omega⟩
  let B : Series S f (Flags.count n m) K :=
    ⟨A.part ∘ pick,fun t => A.sub (pick t),fun t => A.full (pick t),
      fun {t v} tv => A.gaps (show pick t < pick v by
        change 2*t.val < 2*v.val
        omega)⟩
  have gap : Flags.Gap B s 100 := by
    intro t v tv i hi j hj
    let u : Fin (2*Flags.count n m) := ⟨2*t.val+1,by omega⟩
    have tu : pick t < u := Nat.lt_succ_self _
    have uv : u < pick v := by
      change 2*t.val+1 < 2*v.val
      omega
    obtain ⟨l,hl⟩ := A.full u
    have a := d.advance _ (B.sub _ hi) _ (A.sub _ hl) (A.gaps tu i hi l hl)
    have b := d.advance _ (A.sub _ hl) _ (B.sub _ hj) (A.gaps uv l hl j hj)
    have pos := S.positive_d l (A.sub _ hl)
    linarith only [a,b,pos,mul_le_mul_of_nonneg_right tiny pos.le]
  exact (Flags.cover_at B (P.bound q S) d (V.test q) gap many pk size large).mono
    fun _ _ e => ⟨e.1,fun t => e.2 (pick t)⟩

end
end Voronoi.Short
