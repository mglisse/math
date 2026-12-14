import Voronoi.Exponent.CostRank

/-!
# The cost split at a horizontal node

Use disjoint inner and outer lists of annuli. Failure of the large
condition at even one inner step forces the small condition at every
outer step for that pair. Only the angular case uses a rank test.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

def skip (d b : ℕ) : Fin b ↪o Fin (d+b) :=
  OrderEmbedding.ofStrictMono (fun k => Fin.natAdd d k)
    fun _ _ h => Nat.add_lt_add_left h _

theorem precedes (j : Fin n) (k : Fin b) :
    firstN (Nat.le_add_right n b) j < skip n b k := by
  change j.val < n+k.val
  omega

theorem cheap_of_gap {A : Annuli (n+b) κ} (p : 0 < ζ)
    (wide : 10000 ≤ δ^2*κ*ζ) (w : u.Packed A x y)
    (small : ∃ j : Fin n, ζ*max (u.cost x) (u.cost y) <
      A.hi (firstN (Nat.le_add_right n b) j)) (k : Fin b) :
    ∃ i, Cheap u δ i x y ∧
      u.radius i ∈ Icc ((A.select (skip n b)).lo k) ((A.select (skip n b)).hi k) := by
  obtain ⟨j,h⟩ := small
  obtain ⟨i,g,r⟩ := w.more (skip n b k)
  have ik : 0 < κ := pos_of_mul_pos_right (pos_of_mul_pos_left
    (lt_of_lt_of_le (by norm_num) wide) p.le) (sq_nonneg _)
  have d := (A.gaps (precedes j k)).trans r.1
  have v := le_trans (mul_le_mul_of_nonneg_left h.le ik.le) d
  have z : 10000*max (u.cost x) (u.cost y) ≤ δ^2*u.radius i := by
    linarith only [mul_le_mul_of_nonneg_right wide
      ((u.cost_pos x).le.trans (le_max_left _ (u.cost y))),
      mul_le_mul_of_nonneg_left v (sq_nonneg δ)]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10000),max_le_iff] at z
  exact ⟨i,⟨g,w.left,w.right,z.1,z.2⟩,r⟩

theorem split_at {v : ℕ} {rate : ℝ} (test : LiftedSlice.MovingTest E q rate χ) (pr : 1 ≤ rate)
    (p : Polar.Test E q χ) (bound : p.Controls S v) (_pe : 0 < η) (pos : 0 < ζ)
    (low : Comparable E q m l η α θ ζ K χ) (high : Disparate E q D L η θ ζ K χ)
    (s : Prepared S N α θ o) (cost : 2*α ≤ p.δ) (gap : K ≤ κ)
    (angular : 24*p.K ≤ κ) (large : 25*rate ≤ p.δ*κ) (wide : 10000 ≤ p.δ^2*κ*ζ)
    (many : 2*Cheap.span p test < b) (A : Annuli (m+D+b) κ)
    (cover : ∀ ⦃x y⦄, F x y → u.Packed A x y) :
    Sparse univ F q (16*(L*(3*l+2))+2^b*(v+test.price (Cheap.span p test+1) (Budget.levels S.n))) := by
  let G := fun x y => F x y ∧ ∀ k : Fin (m+D),
    A.hi (firstN (Nat.le_add_right (m+D) b) k) ≤ ζ*max (u.cost x) (u.cost y)
  let H := fun x y => F x y ∧ ¬ G x y
  have g : Sparse univ G q (16*(L*(3*l+2))) := by
    refine large_costs low high s gap (Nat.le_add_right m D) (Nat.le_add_left D m)
      (u:=u) (A:=A.select (firstN (Nat.le_add_right (m+D) b))) ?_
    exact fun _ _ h => ⟨(cover h.1).select _,h.2⟩
  have h : Sparse univ H q (2^b*(v+test.price (Cheap.span p test+1) (Budget.levels S.n))) := by
    refine Cheap.cover_at test pr p bound s cost angular large many
      (u:=u) (A:=A.select (skip (m+D) b)) ?_
    intro x y w
    have d := mt (fun t => (show G x y from ⟨w.1,t⟩)) w.2
    exact cheap_of_gap pos wide (cover w.1) (by push Not at d; exact d)
  exact (g.union h).mono fun x y f => (em (G x y)).imp_right fun r => ⟨f,r⟩

section
variable {S : Sample E} {o : Finset S.label} {u : Node S N} {F : S.label → S.label → Prop}

theorem split_with (test : LiftedSlice.MovingTest E q)
    (p : Polar.Test E q) (_pe : 0 < η) (pos : 0 < ζ)
    (low : Comparable E q m l η α θ ζ K) (high : Disparate E q D L η θ ζ K)
    (s : Prepared S N α θ o) (cost : 2*α ≤ p.δ) (gap : K ≤ κ)
    (angular : 24*p.K ≤ κ) (large : 25 ≤ p.δ*κ) (wide : 10000 ≤ p.δ^2*κ*ζ)
    (many : 2*Cheap.span p test < b) (A : Annuli (m+D+b) κ)
    (cover : ∀ ⦃x y⦄, F x y → u.Packed A x y) :
    Sparse univ F q ((16*(L*(3*l+2))+Cheap.budget p test b (Budget.levels S.n))*Budget.levels S.n) := by
  refine (split_at test le_rfl p (p.cover S) _pe pos low high s cost gap angular
    (by simpa using large) wide many A cover).grow ?_
  rw [Nat.add_mul,Cheap.budget,Nat.mul_assoc (2^b),Nat.add_mul]
  have pay (x : ℕ) := Nat.le_mul_of_pos_right x (Budget.levels_pos S.n)
  exact Nat.add_le_add (pay _) (Nat.mul_le_mul_left _ (Nat.add_le_add_left (pay _) _))

theorem split (seed : Frame E) {R : ℕ} (components : LiftedSlice.Uniform E q R)
    (p : Polar.Test E q) (pe : 0 < η) (pos : 0 < ζ)
    (low : Comparable E q m l η α θ ζ K) (high : Disparate E q D L η θ ζ K)
    (s : Prepared S N α θ o) (cost : 2*α ≤ p.δ) (gap : K ≤ κ)
    (angular : 24*p.K ≤ κ) (large : 25 ≤ p.δ*κ) (wide : 10000 ≤ p.δ^2*κ*ζ)
    (many : 2*Cheap.length p R < b) (A : Annuli (m+D+b) κ)
    (cover : ∀ ⦃x y⦄, F x y → u.Packed A x y) :
    Sparse univ F q ((16*(L*(3*l+2))+Cheap.price p R b)*Budget.levels S.n) :=
  split_with (LiftedSlice.moving seed components) p pe pos low high s cost gap angular large wide many A cover

end

theorem solve [ProperSpace E] (seed : Frame E) {R : ℕ}
    (components : LiftedSlice.Uniform E q R) (p : Polar.Test E q)
    (pe : 0 < η) (pos : 0 < ζ) (cost : 2*α ≤ p.δ)
    (low : Comparable E q m l η α θ ζ K) (high : Disparate E q D L η θ ζ K) :
    Solved (Ready α θ) q (E:=E) := by
  let κ := max K (max (24*p.K) (max (25/p.δ) (10000/(p.δ^2*ζ))))
  have g : K ≤ κ := le_max_left _ _
  have gr : 24*p.K ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have pκ : 0 < κ := by linarith only [p.large,gr]
  have v : max (25/p.δ) (10000/(p.δ^2*ζ)) ≤ κ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have y : 25 ≤ p.δ*κ := by
    linarith only [(div_le_iff₀ p.pos).mp ((le_max_left _ _).trans v)]
  have w : 10000 ≤ p.δ^2*κ*ζ := by
    linarith only [(div_le_iff₀ (mul_pos (sq_pos_of_pos p.pos) pos)).mp
      ((le_max_right _ _).trans v)]
  let b := 2*Cheap.length p R+1
  let Single (S : Sample E) := ∀ i ∈ S.M, ∀ j ∈ S.M, j = i
  have simple : Solved Single q := Solved.single fun _ t => t
  refine simple.spatial (F:=E) pκ (m+D+b) (16*(L*(3*l+2))+Cheap.price p R b) ?_
  rintro S ⟨N,o,s⟩
  refine ⟨S.W N,?_,?_⟩
  · intro j _ A
    let u : Node S N := ⟨S.W N j,Height.right s.unit _,A.core,A.core_pos⟩
    refine split seed components p pe pos low high s cost g gr y w
      (Nat.lt_succ_self _) A (u:=u) ?_
    intro x y t
    obtain ⟨i,hi,d⟩ := t.1
    rw [dist_eq_norm] at d
    refine ⟨rfl,⟨i,Sample.hit hi,d⟩,?_⟩
    intro k
    obtain ⟨i,hi,d⟩ := t.2 k
    rw [dist_eq_norm] at d
    exact ⟨i,Sample.hit hi,d⟩
  · intro i _
    apply represents
    intro j hj k hk
    obtain ⟨ja,je⟩ := mem_fiber.mp hj
    obtain ⟨ka,ke⟩ := mem_fiber.mp hk
    exact S.center_inj ka ja (s.same ka ja (ke.trans je.symm))

end Voronoi.Exponent.NearFoot
