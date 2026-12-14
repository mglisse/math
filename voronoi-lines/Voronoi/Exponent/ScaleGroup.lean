import Voronoi.Exponent.CostTest

/-!
# Grouping witnesses by the diameter relative to the rank scale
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

variable {R : ℝ} {V : Finset S.label → Prop}

structure Row (u : Node S N) (η d : ℝ) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  first : u.Seen x
  second : u.Seen y
  left : u.cost x ≤ d
  right : u.cost y ≤ d
  radius : u.radius i ≤ d
  lower : η*d/10 ≤ S.d i

namespace Row

variable (g : Row u η d i x y)
include g

theorem mem : i ∈ S.M := g.hit.mem

theorem hor : ‖S.W N i‖ ≤ 2*d :=
  (u.horizontal i).trans ((add_le_add g.radius ((u.center x).trans g.left)).trans_eq (two_mul d).symm)

theorem upper (s : Prepared S N α θ o) : η*d/10 ≤ θ :=
  g.lower.trans (s.diam _ g.mem)

theorem small (s : Prepared S N α θ o) (p : 0 < η) (cap : 240*θ ≤ η) : d ≤ 1/24 := by
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [g.upper s,cap]

theorem foot (s : Prepared S N α θ o) :
    ∃ x ∈ i, ‖S.Q i x‖ ≤ 6*d ∧ |z N (S.Q i x)| ≤ 35*d^2 :=
  ⟨x,g.hit.left,s.cost_foot g.first g.mem g.left g.radius⟩

end Row

theorem row (s : Prepared S N α θ o) (w : Chain u A ζ x y) (le : u.cost x ≤ u.cost y)
    (low : η*d ≤ u.cost y) (right : u.cost y ≤ d) (gap : 1 ≤ κ)
    (tiny : ζ ≤ 1/2) (k) : ∃ i, Row u η d i x y ∧ u.radius i ∈ Icc (A.lo k) (A.hi k) := by
  obtain ⟨i,h,r⟩ := w.1.more k
  have inside : u.core ≤ u.radius i := by
    rw [w.1.core]
    linarith only [A.near k,r.1,mul_le_mul_of_nonneg_right gap A.core_pos.le]
  have z := (r.2.trans (w.2 k)).trans (mul_le_mul_of_nonneg_right tiny (u.cost_pos _).le)
  have pd := (u.cost_pos _).trans_le right
  refine ⟨i,⟨h,w.1.left,w.1.right,le.trans right,right,?_,?_⟩,r⟩
  · linarith only [z,right,pd]
  · have hor : ‖S.W N i‖ ≤ S.d i := s.hor_cap h.mem
    have cap : u.cost y ≤ 8*S.d i ∨ u.cost y ≤ u.radius i + S.d i := by
      unfold Node.cost
      rcases le_total (size N (S.L y)) (max ‖u.O‖ u.core) with b|b
      · rw [max_eq_right b]
        exact .inr (max_le (by linarith only [u.base i,hor])
          (by linarith only [inside,S.positive_d i h.mem]))
      · rw [max_eq_left b]
        exact .inl (s.size_cap h.mem h.right)
    rcases cap with t|t <;> linarith only [t,low,z,S.positive_d i h.mem]

/-- Every tested edge has an observation of the specified type
on each annulus. -/
def Rows (u : Node S N) (η d : ℝ) (A : Annuli n κ) (V : Finset S.label → Prop)
    (x y : S.label) := ∀ k, ∃ i, Row u η d i x y ∧ V i ∧ u.radius i ∈ Icc (A.lo k) (A.hi k)

theorem Rows.select (w : Rows u η d A V x y) (e : Fin b ↪o Fin n) :
    Rows u η d (A.select e) V x y := fun k => w (e k)

structure RangeRule (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q n l : ℕ) (η α θ K : ℝ) (P : ℝ → ℝ → Prop) (χ : Option ℕ := none) : Prop where
  apply : ∀ {S : Sample E χ} {N : E} {o : Finset S.label} {u : Node S N}
    {κ : ℝ} {A : Annuli n κ} {F : S.label → S.label → Prop} {d : ℝ},
    Prepared S N α θ o → K ≤ κ → 0 < d →
    (∀ ⦃x y⦄, F x y → Rows u η d A (fun i => P d (S.d i)) x y) → Sparse univ F q l

theorem range_split (tiny : ζ ≤ 1/2)
    (lo : RangeRule E q m l η α θ K (fun d r => r ≤ R*d) χ)
    (hi : RangeRule E q D L η α θ K (fun d r => R*d ≤ r) χ)
    (one : 1 ≤ K) :
    Comparable E q (2*(m+D)+1) (2^(2*(m+D)+1)*(l+L)) η α θ ζ K χ := by
  refine ⟨?_⟩
  intro S N o u κ A F d s gap pd w
  let V (t : Bool) (i : Finset S.label) := if t then R*d ≤ S.d i else S.d i ≤ R*d
  let P (t : Bool) (k) (x y) :=
    ∃ i, Row u η d i x y ∧ V t i ∧ u.radius i ∈ Icc (A.lo k) (A.hi k)
  refine Sparse.steps P (show Fintype.card Bool * (m+D) < 2*(m+D)+1 from Nat.lt_succ_self _)
    ?_ ?_
  · intro x y g k
    obtain ⟨v,a,b,c⟩ := w g
    obtain ⟨i,h,r⟩ := row s v a b c (one.trans gap) tiny k
    rcases le_total (S.d i) (R*d) with t|t
    · exact ⟨false,i,h,t,r⟩
    · exact ⟨true,i,h,t,r⟩
  intro t e
  cases t with
  | false =>
    let j := firstN (show m ≤ m+D+1 by omega)
    refine (lo.apply s gap pd (u:=u) (A:=(A.select e).select j) (F:=_)
      (fun _ _ h k => h.2 (j k))).grow (Nat.le_add_right _ _)
  | true =>
    let j := firstN (show D ≤ m+D+1 by omega)
    refine (hi.apply s gap pd (u:=u) (A:=(A.select e).select j) (F:=_)
      (fun _ _ h k => h.2 (j k))).grow (Nat.le_add_left _ _)

end Voronoi.Exponent.NearFoot
