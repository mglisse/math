import Voronoi.Exponent.GeometricChain

/-!
# An alternative in the order of the blocks

Divide the steps into n rows of m comparisons of consecutive blocks.
Leave a space so the compared blocks for any two rows are strictly
ordered. Either every row contains a step with two advancing feet, or
one whole row has a smaller foot throughout. Coding the outcome costs
only a constant depending on n and m.
-/

namespace Voronoi.Exponent.Nearest.Flags

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q D k : ℕ} {S : Sample E χ} {f : Finset S.label → ℝ}
variable {s K R : ℝ} {dir : Bool} {N : E} {F : S.label → S.label → Prop}
variable {p : Polar.Test E q χ}

def count (n m : ℕ) := n*(m+1)+1

def prev (t : Fin n) (u : Fin m) : Fin (count n m) :=
  ⟨t.val*(m+1)+u.val,by
    have e := Nat.mul_le_mul_right (m+1) (show t.val+1 ≤ n from t.isLt)
    rw [Nat.add_mul,one_mul] at e
    unfold count
    omega⟩

def cur (t : Fin n) (u : Fin m) : Fin (count n m) :=
  ⟨t.val*(m+1)+u.val+1,by
    have e := Nat.mul_le_mul_right (m+1) (show t.val+1 ≤ n from t.isLt)
    rw [Nat.add_mul,one_mul] at e
    unfold count
    omega⟩

theorem earlier (t : Fin n) (u : Fin m) : prev t u < cur t u := Nat.lt_succ_self _

theorem neighbor (t : Fin n) {u v : Fin m} (e : u.val+1 = v.val) :
    cur t u = prev t v := by
  apply Fin.ext
  dsimp only [cur,prev]
  omega

theorem separated {t v : Fin n} (lt : t < v) (u w : Fin m) :
    cur t u < prev v w := by
  change t.val*(m+1)+u.val+1 < v.val*(m+1)+w.val
  have g := Nat.mul_le_mul_right (m+1) (show t.val+1 ≤ v.val from lt)
  rw [Nat.add_mul,one_mul] at g
  omega

def Low (S : Sample E χ) (s : ℝ) (i j : Finset S.label) (x y : S.label) :=
  ‖S.Q j x‖ < s*S.d i ∨ ‖S.Q j y‖ < s*S.d i

structure Data (S : Sample E χ) (f : Finset S.label → ℝ) (p : Polar.Test E q χ)
    (K R s : ℝ) (N : E) (dir : Bool) (F : S.label → S.label → Prop) : Prop where
  unit : ‖N‖ = 1
  base : Positioned S
  ps : 0 < s
  rate : 1 < R
  advance : ∀ i ∈ S.M, ∀ j ∈ S.M, K*f i < f j → 201*S.d i < s*S.d j
  turn : ∀ i ∈ S.M, ∀ j ∈ S.M, K*f i < f j → ∀ ⦃x y⦄, F x y →
    S.Hit j x y → Low S s i j x y → Gain dir R (Polar.β S N i) (Polar.β S N j)
  sides : ∀ i ∈ S.M, ∀ j ∈ S.M, K*f i < f j → ∀ ⦃x y⦄, F x y →
    S.Hit i x y → S.Hit j x y → Low S s i j x y → Polar.Witness S N p.δ j x y

variable (A : Series S f (count n m) K)

def Flag (s : ℝ) (t : Fin n) (u : Fin m) (x y : S.label) : Prop :=
  ∃ j ∈ A.part (cur t u), S.Hit j x y ∧
    ∃ i ∈ A.part (prev t u), ¬ Low S s i j x y

def Each (s : ℝ) (r : Fin n → Fin m) (x y : S.label) : Prop :=
  ∀ t, Flag A s t (r t) x y

def NoneIn (s : ℝ) (F : S.label → S.label → Prop) (t : Fin n) (x y : S.label) : Prop :=
  F x y ∧ A.record x y ∧ ∀ u, ¬ Flag A s t u x y

def Gap (s rate : ℝ) : Prop :=
  ∀ ⦃t v⦄, t < v → ∀ i ∈ A.part t, ∀ j ∈ A.part v, rate*(201*S.d i) < s*S.d j

theorem gap_one (d : Data S f p K R s N dir F) : Gap A s 1 := by
  intro t v l i hi j hj
  rw [one_mul]
  exact d.advance _ (A.sub _ hi) _ (A.sub _ hj) (A.gaps l i hi j hj)

theorem lifted_with {rate : ℝ} (d : Data S f p K R s N dir F) (test : LiftedSlice.MovingTest E q rate χ) (gap : Gap A s rate)
    (many : test.need ≤ n)
    (r : Fin n → Fin m) :
    Sparse univ (Each A s r) q (test.price n (Budget.levels S.n)) := by
  by_cases used : ∃ x y, Each A s r x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,one⟩ := used
  obtain ⟨l,u,lo,up,bd⟩ := A.extrema S.d
  let a := fun t => s*S.d (l (prev t (r t)))
  let z := fun t => 201*S.d (u (cur t (r t)))
  have hit {t : Fin n} {x y} (e : Flag A s t (r t) x y) :
      ∃ j, S.Hit j x y ∧ LiftedSlice.Band S j x y (a t) (z t) := by
    obtain ⟨j,hj,g,i,hi,ok⟩ := e
    refine ⟨j,g,?_⟩
    intro k h
    have small : s*S.d i ≤ ‖S.Q j k‖ := by
      rcases h with rfl|rfl
      · exact le_of_not_gt fun q => ok (.inl q)
      · exact le_of_not_gt fun q => ok (.inr q)
    exact ⟨(mul_le_mul_of_nonneg_left (bd _ i hi).1 d.ps.le).trans small,
      (d.base j g.mem k (g.mem_of h)).trans
        (mul_le_mul_of_nonneg_left (bd _ j hj).2 (by norm_num))⟩
  refine test.cover (S:=S) many (a:=a) (z:=z) ?_ ?_ ?_ ?_
  · exact fun _ => mul_nonneg d.ps.le (S.positive_d _ (A.sub _ (lo _))).le
  · intro t
    obtain ⟨_,_,w⟩ := hit (one t)
    exact (w x (.inl rfl)).1.trans (w x (.inl rfl)).2
  · intro t v lt
    exact gap (separated lt (r t) (r v)) _ (up _) _ (lo _)
  · exact fun _ _ g t => hit (g t)

section
variable {S : Sample E} {f : Finset S.label → ℝ} {F : S.label → S.label → Prop}
variable {p : Polar.Test E q} (A : Series S f (count n m) K)

theorem lifted (d : Data S f p K R s N dir F) (seed : Frame E)
    (comp : LiftedSlice.Uniform E q D) (many : LiftedSlice.length q D ≤ n)
    (r : Fin n → Fin m) :
    Sparse univ (Each A s r) q (LiftedSlice.cost n) :=
  lifted_with A d (LiftedSlice.moving seed comp) (gap_one A d) many r

end

theorem turning {l : ℕ} (bound : p.Controls S l) (d : Data S f p K R s N dir F)
    (pk : 0 < k) (size : p.b*k ≤ m) (large : p.K ≤ R^k) (t : Fin n) :
    Sparse univ (NoneIn A s F t) q l := by
  let B := Polar.β S N
  let V := fun u => (A.part (cur t u)).filter fun j =>
    0 < B j ∧ ∀ i ∈ A.part (prev t u), Gain dir R (B i) (B j)
  have link : Chain V B dir R := by
    intro u v e i hi j hj
    have mem := (mem_filter.mp hi).1
    rw [neighbor t e] at mem
    exact (mem_filter.mp hj).2.2 i mem
  refine p.chain bound d.unit d.rate pk size large V link (fun _ _ h => (mem_filter.mp h).2.1) ?_
  intro x y g u
  obtain ⟨e,z,none⟩ := g
  obtain ⟨j,hj,b⟩ := z (cur t u)
  have low (i) (hi : i ∈ A.part (prev t u)) : Low S s i j x y :=
    of_not_not fun h => none u ⟨j,hj,b,i,hi,h⟩
  have cmp (i) (hi : i ∈ A.part (prev t u)) := A.gaps (earlier t u) i hi j hj
  obtain ⟨i,hi,a⟩ := z (prev t u)
  have witness := d.sides i a.mem j b.mem (cmp i hi) e a b (low i hi)
  exact ⟨j,mem_filter.mpr ⟨hj,witness.pos,fun _ hz =>
    d.turn _ (A.sub _ hz) j b.mem (cmp _ hz) e b (low _ hz)⟩,witness⟩

def cost (n m l : ℕ) := m^n*LiftedSlice.cost n+n*l

def price {rate : ℝ} (test : LiftedSlice.MovingTest E q rate χ) (n m l h : ℕ) :=
  m^n*test.price n h+n*l

theorem cover_at {l : ℕ} {rate : ℝ} (bound : p.Controls S l) (d : Data S f p K R s N dir F) (test : LiftedSlice.MovingTest E q rate χ)
    (gap : Gap A s rate)
    (many : test.need ≤ n)
    (pk : 0 < k) (size : p.b*k ≤ m) (large : p.K ≤ R^k) :
    Sparse univ (fun x y => F x y ∧ A.record x y) q (price test n m l (Budget.levels S.n)) := by
  let good := fun x y => ∀ t, ∃ u, Flag A s t u x y
  let bad := fun x y => ∃ t, NoneIn A s F t x y
  have one : Sparse univ good q (m^n*test.price n (Budget.levels S.n)) := by
    refine Sparse.finite (Each A s) (by simp) ?_ (lifted_with A d test gap many)
    intro x y g
    choose r hr using g
    exact ⟨r,hr⟩
  have two : Sparse univ bad q (n*l) :=
    Sparse.finite (NoneIn A s F) (Fintype.card_fin _).le (fun _ _ e => e)
      (turning A bound d pk size large)
  have result := one.union two
  refine result.mono ?_
  · intro x y e
    by_cases every : good x y
    · exact .inl every
    unfold good at every
    push Not at every
    obtain ⟨t,h⟩ := every
    exact .inr ⟨t,e.1,e.2,h⟩

section
variable {S : Sample E} {f : Finset S.label → ℝ} {F : S.label → S.label → Prop}
variable {p : Polar.Test E q} (A : Series S f (count n m) K)

theorem cover_with (d : Data S f p K R s N dir F) (test : LiftedSlice.MovingTest E q)
    (many : test.need ≤ n)
    (pk : 0 < k) (size : p.b*k ≤ m) (large : p.K ≤ R^k) :
    Sparse univ (fun x y => F x y ∧ A.record x y) q (price test n m p.l (Budget.levels S.n)*Budget.levels S.n) := by
  refine (cover_at A (p.cover S) d test (gap_one A d) many pk size large).grow ?_
  rw [price,price,Nat.add_mul,← Nat.mul_assoc n]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n)) _

theorem cover (d : Data S f p K R s N dir F) (seed : Frame E)
    (comp : LiftedSlice.Uniform E q D) (many : LiftedSlice.length q D ≤ n)
    (pk : 0 < k) (size : p.b*k ≤ m) (large : p.K ≤ R^k) :
    Sparse univ (fun x y => F x y ∧ A.record x y) q (cost n m p.l*Budget.levels S.n) :=
  cover_with A d (LiftedSlice.moving seed comp) many pk size large

end

theorem length_exists (p : Polar.Test E q χ) (large : 1 < R) :
    ∃ k : ℕ, 0 < k ∧ p.K ≤ R^k := by
  obtain ⟨k,s⟩ := pow_unbounded_of_one_lt p.K large
  refine ⟨k,?_,s.le⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at s
  linarith only [s,p.large]

section
variable {S : Sample E} {f : Finset S.label → ℝ} {F : S.label → S.label → Prop}
variable {p : Polar.Test E q} (A : Series S f (count n m) K)

/-- Useful when all pairs of the current marks are tested. -/
theorem whole (d : Data S f p K R s N dir (fun _ _ => True)) (seed : Frame E)
    (comp : LiftedSlice.Uniform E q D) (many : LiftedSlice.length q D ≤ n)
    (pk : 0 < k) (size : p.b*k ≤ m) (large : p.K ≤ R^k) :
    Sparse univ A.record q (cost n m p.l*Budget.levels S.n) :=
  (cover A d seed comp many pk size large).mono fun _ _ h => ⟨trivial,h⟩

end

end Voronoi.Exponent.Nearest.Flags
