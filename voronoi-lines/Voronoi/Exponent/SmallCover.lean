import Voronoi.Exponent.SmallCosts

/-!
# Counting simultaneous small labels by angular or lifted steps
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D : ℕ}

namespace Cheap

def Flag (S : Sample E χ) (N : E) (δ : ℝ) (A : Annuli n κ)
    (c : Bool) (k : Fin n) (x y : S.label) :=
  if c then ∃ i, Polar.Witness S N δ i x y ∧
    Polar.β S N i ∈ Icc (A.lo k/6) (4*A.hi k)
  else ∃ i, S.Hit i x y ∧ LiftedSlice.Band S i x y (δ*A.lo k/4) (6*A.hi k)

theorem flag (g : Cheap u δ i x y) (a : Prepared S N α θ o) (p : 0 < δ)
    (tiny : δ ≤ 1) (cost : 2*α ≤ δ) {k : Fin n} (r : u.radius i ∈ Icc (A.lo k) (A.hi k)) :
    ∃ c, Flag S N δ A c k x y := by
  rcases g.split a p tiny cost with small|move
  · have z := a.height i g.hit.mem
    have d := g.window p tiny
    refine ⟨true,i,small,?_⟩
    rw [Sample.beta,Set.mem_Icc,le_div_iff₀ (a.alt_pos g.hit.mem),div_le_iff₀ (a.alt_pos g.hit.mem)]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_right z.2 (A.lo_pos k).le,r.1,d.1],
      by linarith only [mul_le_mul_of_nonneg_right z.1 (A.hi_pos k).le,r.2,d.2]⟩
  · refine ⟨false,i,g.hit,?_⟩
    intro z h
    obtain ⟨l,w⟩ := move z h
    exact ⟨by linarith only [l,mul_le_mul_of_nonneg_left r.1 p.le],by linarith only [w,r.2]⟩

theorem polar {l : ℕ} (p : Polar.Test E q χ) (bound : p.Controls S l) (unit : ‖N‖ = 1) (gap : 24*p.K ≤ κ)
    (g : Fin p.b → Fin n) (ord : StrictMono g)
    (w : ∀ ⦃x y⦄, F x y → ∀ k, Flag S N p.δ A true (g k) x y) :
    Sparse univ F q l := by
  refine (bound N unit (fun k => A.lo (g k)/6) (fun k => 4*A.hi (g k))
    (fun k => by have := A.lo_pos (g k); positivity)
    (fun k => by linarith only [A.valid (g k),A.lo_pos (g k)]) ?_).mono
      (fun _ _ h k => w h k)
  intro k j lt
  linarith only [mul_le_mul_of_nonneg_right gap (A.hi_pos (g k)).le,A.gaps (ord lt)]

theorem lifted_with {rate : ℝ} (test : LiftedSlice.MovingTest E q rate χ) (pr : 1 ≤ rate)
    (p : 0 < δ) (tiny : δ ≤ 1) (gap : 25*rate ≤ δ*κ)
    (many : test.need ≤ b) (g : Fin b → Fin n) (ord : StrictMono g)
    (w : ∀ ⦃x y⦄, F x y → ∀ k, Flag S N δ A false (g k) x y) :
    Sparse univ F q (test.price b (Budget.levels S.n)) := by
  refine test.cover many
    (a:=fun k => δ*A.lo (g k)/4) (z:=fun k => 6*A.hi (g k)) ?_ ?_ ?_ (fun _ _ h k => w h k)
  · intro k
    have := A.lo_pos (g k)
    positivity
  · intro k
    linarith only [mul_le_mul_of_nonneg_right tiny (A.lo_pos (g k)).le,
      A.valid (g k),A.lo_pos (g k)]
  · intro k j lt
    linarith only [mul_le_mul_of_nonneg_right gap (A.hi_pos (g k)).le,
      mul_le_mul_of_nonneg_left (A.gaps (ord lt)) p.le,
      mul_pos (zero_lt_one.trans_le pr) (A.hi_pos (g k))]

theorem lifted {S : Sample E} {F : S.label → S.label → Prop} (seed : Frame E) (components : LiftedSlice.Uniform E q D)
    (p : 0 < δ) (tiny : δ ≤ 1) (gap : 25 ≤ δ*κ)
    (many : LiftedSlice.length q D ≤ b) (g : Fin b → Fin n) (ord : StrictMono g)
    (w : ∀ ⦃x y⦄, F x y → ∀ k, Flag S N δ A false (g k) x y) :
    Sparse univ F q (LiftedSlice.cost b) :=
  lifted_with (LiftedSlice.moving seed components) le_rfl p tiny (by simpa using gap) many g ord w

def length (p : Polar.Test E q χ) (D : ℕ) := p.b + LiftedSlice.length q D
def price (p : Polar.Test E q χ) (D n : ℕ) :=
  2^n*(p.l + LiftedSlice.cost (length p D+1))

def span {rate : ℝ} (p : Polar.Test E q χ) (test : LiftedSlice.MovingTest E q rate χ) := p.b + test.need

def budget {rate : ℝ} (p : Polar.Test E q χ) (test : LiftedSlice.MovingTest E q rate χ) (n h : ℕ) :=
  2^n*(p.l + test.price (span p test+1) h)

theorem cover_at {l : ℕ} {rate : ℝ} (test : LiftedSlice.MovingTest E q rate χ) (pr : 1 ≤ rate)
    (p : Polar.Test E q χ) (bound : p.Controls S l) (a : Prepared S N α θ o)
    (cost : 2*α ≤ p.δ) (gap : 24*p.K ≤ κ) (large : 25*rate ≤ p.δ*κ)
    (many : 2*span p test < n)
    (w : ∀ ⦃x y⦄, F x y → ∀ k, ∃ i, Cheap u p.δ i x y ∧ u.radius i ∈ Icc (A.lo k) (A.hi k)) :
    Sparse univ F q (2^n * (l + test.price (span p test+1) (Budget.levels S.n))) := by
  refine Sparse.steps (Flag S N p.δ A) many ?_ ?_
  · intro x y g k
    obtain ⟨i,h,r⟩ := w g k
    exact h.flag a p.pos p.small cost r
  intro c g
  cases c with
  | false =>
    refine (lifted_with test pr p.pos p.small large (b:=span p test+1)
      (by unfold span; omega) g g.strictMono (N:=N) (A:=A) (F:=_)
      (fun _ _ h => h.2)).grow ?_
    exact Nat.le_add_left _ _
  | true =>
    have le : p.b ≤ span p test+1 := by unfold span; omega
    let j (k : Fin p.b) := g (k.castLE le)
    have ord : StrictMono j := fun _ _ h => g.strictMono h
    refine (polar p bound a.unit gap j ord (A:=A) (F:=_) (fun _ _ h k => h.2 (k.castLE le))).grow ?_
    exact Nat.le_add_right _ _

section
variable {S : Sample E} {o : Finset S.label} {u : Node S N}
variable {F : S.label → S.label → Prop}

theorem cover_with (test : LiftedSlice.MovingTest E q)
    (p : Polar.Test E q) (a : Prepared S N α θ o)
    (cost : 2*α ≤ p.δ) (gap : 24*p.K ≤ κ) (large : 25 ≤ p.δ*κ)
    (many : 2*span p test < n)
    (w : ∀ ⦃x y⦄, F x y → ∀ k, ∃ i, Cheap u p.δ i x y ∧ u.radius i ∈ Icc (A.lo k) (A.hi k)) :
    Sparse univ F q (budget p test n (Budget.levels S.n)*Budget.levels S.n) := by
  refine (cover_at test le_rfl p (p.cover S) a cost gap (by simpa using large) many
    (A:=A) w).grow ?_
  rw [budget,Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n)) _)

theorem cover (seed : Frame E) (components : LiftedSlice.Uniform E q D)
    (p : Polar.Test E q) (a : Prepared S N α θ o)
    (cost : 2*α ≤ p.δ) (gap : 24*p.K ≤ κ) (large : 25 ≤ p.δ*κ)
    (many : 2*length p D < n)
    (w : ∀ ⦃x y⦄, F x y → ∀ k, ∃ i, Cheap u p.δ i x y ∧ u.radius i ∈ Icc (A.lo k) (A.hi k)) :
    Sparse univ F q (price p D n*Budget.levels S.n) :=
  cover_with (LiftedSlice.moving seed components) p a cost gap large many w

end
end Cheap
end Voronoi.Exponent.NearFoot
