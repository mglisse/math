import Voronoi.Falling.Intervals

/-!
# The three comparisons obtained from the two colors
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def amount (P : Angles χ) (K C : ℝ) :=
  max (max K 20000000) (C*(2*threshold P))

theorem split_for (b : Setup c ε η J) (e : 1 ≤ n)
    (l : amount P K C ≤ unitCost η n*2^m) (p : 0 < d) (q : 0 < D)
    (col : Dyadic.color m d = Dyadic.color m D) (v : Dyadic.idx d < Dyadic.idx D) :
    K*d < D ∧ 20000000*d ≤ unitCost η n*D ∧
      C*(2*threshold P*d) ≤ unitCost η n*D := by
  have g : (2:ℝ)^m*d < D := Dyadic.gap le_rfl p q col v
  have z := scale_up b.ph e l p g.le
  have cap : unitCost η n < 1 := (budget b.ph e).2.trans_lt (by linarith only [b.eh,b.ec,b.tiny])
  have u := (mul_le_mul_of_nonneg_right (le_max_left ..) p.le).trans z
  exact ⟨((mul_le_mul_of_nonneg_right (le_max_left ..) p.le).trans u).trans_lt
    (mul_lt_of_lt_one_left q cap),
    (mul_le_mul_of_nonneg_right (le_max_right ..) p.le).trans u,
    (mul_assoc ..).ge.trans ((mul_le_mul_of_nonneg_right (le_max_right ..) p.le).trans z)⟩

def rate (P : Angles χ) (K η J : ℝ) := amount P K (cost η J)

theorem split (b : Setup c ε η J) (e : 1 ≤ n)
    (l : rate P K η J ≤ unitCost η n*2^m) (p : 0 < d) (q : 0 < D)
    (col : Dyadic.color m d = Dyadic.color m D) (v : Dyadic.idx d < Dyadic.idx D) :
    K*d < D ∧ 20000000*d ≤ unitCost η n*D ∧
      cost η J*(2*threshold P*d) ≤ unitCost η n*D := split_for b e l p q col v

theorem strict_of_group (b : Group S c J a t) (tiny : threshold P*c ≤ 1) (mi : i ∈ S.M) : left P S i < t i := by
  refine (ends P mi).2.trans_lt ?_
  rw [b.size _ mi]
  have g := mul_le_mul_of_nonneg_left (b.small _ mi) (threshold_pos P).le
  linarith only [mul_le_mul_of_nonneg_right (g.trans tiny) (b.pt _ mi).le,b.pt _ mi]

namespace Rows
variable (b : Rows S c ε η J a t h)
include b

theorem monotone_t (mi : i ∈ S.M) (mj : j ∈ S.M) (gap : 2*S.d i ≤ S.d j) :
    t i ≤ t j := by
  by_contra! deny
  have d := S.positive_d _ mi
  have q : a j*S.d j ≤ 2*(a i*S.d i) := by
    linarith only [b.order _ mi _ mj gap,(b.width _ mj).2,(b.width _ mi).1]
  have z := mul_le_mul deny.le q (mul_pos (b.pa _ mj) (S.positive_d _ mj)).le (b.pt _ mi).le
  linarith only [z,b.identity mi,b.identity mj,pow_le_pow_left₀ (by linarith only [d]) gap 2,
    pow_pos d 2]

theorem strict (tiny : threshold P*c ≤ 1) (mi : i ∈ S.M) : left P S i < t i :=
  strict_of_group b.toGroup tiny mi

end Rows

def Sorted (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h, Arranged P S c ε η J (unitCost η (levels S.n)) a t h

theorem sorted (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Sorted P c ε η J) := by
  refine (grouped V P p low).layers (Repetition.Small.const 3) ?_
  rintro S ⟨a,t,h,d⟩
  obtain ⟨r,m⟩ := d.group
  refine ⟨Fin 3,r,(card_le_univ _).trans (by simp),?_⟩
  intro i mi
  obtain ⟨g,b⟩ := m _ mi
  exact ⟨a,t,h,g,b⟩

end
end Voronoi.Falling
