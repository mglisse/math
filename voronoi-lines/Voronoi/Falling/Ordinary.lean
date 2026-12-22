import Voronoi.Paths.Ordinary
import Voronoi.Windows.Roots
import Voronoi.FixedWidth.Magnitude
import Voronoi.Plateaus.Selection

/-!
# Ordinary paths across a gap from one pressure to the next diameter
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

/-- No width order enters this argument. -/
structure Ordinary (S : Sample R3 χ) (c ε η J δ : ℝ) (a t g : Finset S.label → ℝ) : Prop
    extends Group S c J a t where
  setup : Setup c ε η J
  choice : 128000000*c ≤ 1
  pd : 0 < δ
  low : δ ≤ η
  tiny : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j → 1000000*S.d i ≤ δ*S.d j
  cross : ∀ i ∈ S.M, ∀ j ∈ S.M, g i < g j → 10000000000000000*J*t i ≤ δ*S.d j

namespace Ordinary
variable {r₀ : Finset S.label → Finset S.label}
variable (b : Ordinary S c ε η J δ a t g)
include b

theorem thin (mi : i ∈ S.M) : 1000000000*S.d i ≤ t i := by
  rw [b.size _ mi]
  linarith only [mul_le_mul_of_nonneg_left (b.small _ mi) (b.pt _ mi).le,
    mul_le_mul_of_nonneg_left b.choice (b.pt _ mi).le,b.pt _ mi]

theorem le (mi : i ∈ S.M) : S.d i ≤ t i := by
  linarith only [b.thin mi,S.positive_d _ mi]

theorem gap (mi : i ∈ S.M) (mj : j ∈ S.M) (e : g i < g j) :
    10000000000000000*t i ≤ δ*S.d j := by
  linarith only [b.cross _ mi _ mj e,mul_le_mul_of_nonneg_right b.setup.high (b.pt _ mi).le,
    b.pt _ mi]

theorem big (mi : i ∈ S.M) (mj : j ∈ S.M) (e : g i < g j) :
    4*S.d i ≤ S.d j := by
  linarith only [b.gap mi mj e,b.le mi,b.pt _ mi,
    mul_le_mul_of_nonneg_right (b.low.trans b.setup.hc) (S.positive_d _ mj).le]

theorem steps : PathData S 2 δ (fun _ => 1) S.d := ordinary b.pd b.tiny

theorem group_order (v : Windows.Choice S g r₀) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (e : 2*S.d (r₀ i) ≤ S.d (r₀ j)) : g i < g j := by
  have d := S.positive_d _ (v.mem _ mi)
  by_contra! deny
  rcases deny.eq_or_lt with r|r
  · rw [v.same _ mj _ mi r] at e
    linarith only [e,d]
  have z := b.big (v.mem _ mj) (v.mem _ mi)
    ((v.band _ mj).trans_lt (r.trans_eq (v.band _ mi).symm))
  linarith only [e,d,z]

theorem apart (p : Plateaus.Selection S η δ S.d g I root n) (mi : i ∈ I) (mj : j ∈ I) (e : g (root i) < g (root j))
    (band : Guard.band S i = Guard.band S j) (xi : x ∈ i) (xj : x ∈ j) :
    J*S.d (root i) ≤ ‖S.Q i x-S.Q j x‖ ∨
    J*(t (root i)/2) ≤ S.r i*‖normal S i x-normal S j x‖ := by
  have l := p.mem mi
  have u := p.mem mj
  have low := (p.below mi).trans_lt e
  have d := b.big l u e
  have r := b.cross _ l _ u e
  have z := mul_pos b.setup.jp (b.pt _ l)
  refine p.separate mi mj band ?_ low ?_ xi xj ?_ ?_
  · linarith only [d,S.positive_d _ l]
  · linarith only [b.big (p.inside mi) u low,S.positive_d _ (p.inside mi)]
  · linarith only [r,z,mul_le_mul_of_nonneg_left (b.le l) b.setup.jp.le]
  linarith only [r,z]

theorem terminal (low : 100*c ≤ (P.atQ 0).δ) (size : Windows.Sized P S t g)
    (v : Windows.Choice S g r₀) (high : ∀ i ∈ S.M, S.d i ≤ S.d (r₀ i)) (u : I ⊆ S.M) :
    ∀ A (h : A ⊆ (S.within I u).M), OneBand A (S.d ∘ r₀) → A.Nonempty →
      ∃ D T U, (∀ i ∈ A, (S.d ∘ r₀) i = D) ∧
        Travel.Range (P.atQ (levels S.n)) ((S.within I u).within A h) T D U := by
  let w := S.d ∘ r₀
  rintro A sub ⟨D,pos,band⟩ ⟨i,mi⟩
  have a₀ : A ⊆ S.M := sub.trans u
  have upper (j) (mj : j ∈ A) (k) (mk : k ∈ A) : g j ≤ g k := by
    by_contra! deny
    have q := b.big (v.mem _ (a₀ mk)) (v.mem _ (a₀ mj))
      ((v.band _ (a₀ mk)).trans_lt (deny.trans_eq (v.band _ (a₀ mj)).symm))
    change 4*w k ≤ w j at q
    linarith only [q,(band _ mk).1,(band _ mj).2,pos]
  have eq (j) (mj : j ∈ A) := le_antisymm (upper j mj i mi) (upper i mi j mj)
  obtain ⟨U,q⟩ := size.range b.toGroup b.setup low v high (a₀ mi) a₀ eq
  exact ⟨_,_,U,fun _ m => congrArg S.d (v.same _ (a₀ m) _ (a₀ mi) (eq _ m)),q⟩

end Ordinary

end
end Voronoi.Falling
