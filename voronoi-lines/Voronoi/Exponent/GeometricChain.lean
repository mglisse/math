import Voronoi.Exponent.PolarCodes

/-!
# Consecutive growth of intervals of angles

The multiplicative gain can be less than the gap required by the
angular test. On a consecutive sequence of nonempty sets it suffices
to retain equally spaced indices, reversing them for decreasing angles.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m b q : ℕ} {R K x y : ℝ} {dir : Bool}

def Gain (dir : Bool) (R x y : ℝ) : Prop := if dir then R*x ≤ y else R*y ≤ x

theorem Gain.mul {z r s : ℝ} (a : Gain dir r x y) (d : Gain dir s y z)
    (pr : 0 ≤ r) (ps : 0 ≤ s) : Gain dir (r*s) x z := by
  cases dir
  · change r*s*z ≤ x
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show s*z ≤ y from d) pr).trans a
  · change r*s*x ≤ z
    rw [mul_comm r s,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show r*x ≤ y from a) ps).trans d

def Chain (A : Fin m → Finset ι) (g : ι → ℝ) (dir : Bool) (R : ℝ) : Prop :=
  ∀ t u : Fin m, t.val+1 = u.val → ∀ i ∈ A t, ∀ j ∈ A u, Gain dir R (g i) (g j)

namespace Chain

variable {A : Fin m → Finset ι} {g : ι → ℝ} {t u : Fin m}
variable (h : Chain A g dir R) (ne : ∀ t, (A t).Nonempty) (pos : 1 < R)

include h ne pos in
theorem steps (k : ℕ) (p : 0 < k) (d : t.val+k = u.val) (i) (hi : i ∈ A t)
    (j) (hj : j ∈ A u) : Gain dir (R^k) (g i) (g j) := by
  induction k generalizing u j with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      rw [pow_one]
      exact h t u d i hi j hj
    let v : Fin m := ⟨t.val+k,by omega⟩
    obtain ⟨l,hl⟩ := ne v
    have chain := ih (u:=v) (by omega) rfl l hl
    have a := h v u d _ hl _ hj
    rw [pow_succ]
    exact chain.mul a (by positivity) (by positivity)

include h ne pos in
theorem thin (b k : ℕ) (pk : 0 < k) (size : b*k ≤ m) (large : K ≤ R^k)
    (positive : ∀ t, ∀ i ∈ A t, 0 < g i) :
    ∃ T : Fin b → Fin m, ∀ v w, v < w → ∀ i ∈ A (T v), ∀ j ∈ A (T w), K*g i ≤ g j := by
  let f (i : Fin b) : Fin m :=
    ⟨i.val*k, (Nat.mul_lt_mul_of_pos_right i.isLt pk).trans_le size⟩
  have cmp (i j : Fin b) (lt : i < j) (x) (hx : x ∈ A (f i)) (y) (hy : y ∈ A (f j)) :
      Gain dir K (g x) (g y) := by
    have step := Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from lt)
    rw [Nat.add_mul,one_mul] at step
    let d := (f j).val-(f i).val
    have bound : k ≤ d := by unfold d; dsimp only [f]; omega
    have ge : K ≤ R^d := large.trans (pow_le_pow_right₀ pos.le bound)
    have z := h.steps ne pos d (pk.trans_le bound) (by unfold d; dsimp only [f]; omega)
      x hx y hy
    cases dir
    · exact (mul_le_mul_of_nonneg_right ge (positive _ _ hy).le).trans z
    · exact (mul_le_mul_of_nonneg_right ge (positive _ _ hx).le).trans z
  cases dir
  · exact ⟨fun i => f i.rev,fun _ _ lt _ hx _ hy =>
      cmp _ _ (Fin.rev_lt_rev.mpr lt) _ hy _ hx⟩
  · exact ⟨f,fun _ _ lt => cmp _ _ lt⟩

end Chain

namespace Polar

variable {S : Sample E χ} {F : S.label → S.label → Prop} {N : E} {k : ℕ}

theorem Test.chain {l : ℕ} (p : Test E q χ) (bound : p.Controls S l) (unit : ‖N‖ = 1) (pos : 1 < R)
    (pk : 0 < k) (size : p.b*k ≤ m) (large : p.K ≤ R^k)
    (A : Fin m → Finset (Finset S.label))
    (ok : Chain A (β S N) dir R) (positive : ∀ t, ∀ i ∈ A t, 0 < β S N i)
    (wins : ∀ ⦃x y⦄, F x y → ∀ t, ∃ i ∈ A t, Witness S N p.δ i x y) :
    Sparse univ F q l := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨_,_,g⟩ := used
  have ne (t) : (A t).Nonempty := by
    obtain ⟨i,hi,_⟩ := wins g t
    exact ⟨i,hi⟩
  obtain ⟨T,step⟩ := ok.thin ne pos p.b k pk size large positive
  choose i lo low using fun t => exists_min_image (A (T t)) (β S N) (ne _)
  choose j up high using fun t => exists_max_image (A (T t)) (β S N) (ne _)
  have cut := bound N unit (fun t => β S N (i t)) (fun t => β S N (j t))
    (fun t => positive _ _ (lo t)) (fun t => low t _ (up t))
    (fun t u lt => step t u lt _ (up t) _ (lo u))
  refine cut.mono ?_
  intro x y g t
  obtain ⟨z,hz,w⟩ := wins g (T t)
  exact ⟨z,w,low t _ hz,high t _ hz⟩

end Polar
end Voronoi.Exponent.Nearest
