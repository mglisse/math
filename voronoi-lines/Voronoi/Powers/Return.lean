import Voronoi.Powers.Board

/-!
# A return with one fixed endpoint far along the other line
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {D₁ : Finset S.label → ℝ} {L₁ : Finset S.label → S.label → S.label → ℝ}
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open Stations
variable {B₀ : Stations.Data S.label} {I : Finset (Finset S.label)} {f : ℕ → ℕ}
variable {u₀ v₀ : Bool} {A₀ : Fin n → S.label → S.label → Finset S.label}

namespace Ready
variable (p : Ready S D₁ L₁ c ε η J a t B₀)
variable (w : PinAt S B₀ ε s i x y x) (v : PinAt S B₀ ε s j x y x)
variable (g : D₁ i ≤ L₁ j x y)

include p

theorem small (l : PinAt S B₀ ε s i x y x) : 100000*s ≤ S.d i := by
  have b := l.small
  rw [p.size] at b
  linarith only [b,mul_le_mul_of_nonneg_right
    (p.board.setup.ec.trans p.board.setup.cap) (S.positive_d _ l.hit.mem).le]

theorem near (l : PinAt S B₀ ε s i x y x) (q : PinAt S B₀ ε s j x z x) :
    10*‖S.Q j x-S.Q i x‖ ≤ S.d i := by
  linarith only [p.small l,l.near,q.near,norm_sub_le (S.Q j x) (S.Q i x),S.positive_d _ l.hit.mem]

include w v g

theorem long : 10000000000000000*S.d i ≤ ‖S.Q j y-S.Q j x‖ := by
  have d := p.limits.grow w.hit v.hit
    (by linarith only [p.near w v,S.positive_d _ w.hit.mem]) g
  unfold ShortPairs.length at d
  linarith only [d,S.positive_d _ w.hit.mem]

theorem remote : Stations.Far S s j x y ∧
    1000000*S.d i < 2*|Stations.pos S j y| := by
  have r : 0 ≤ s := (norm_nonneg _).trans w.near
  apply long_station v
  · linarith only [p.small w,r]
  linarith only [p.long w v g,norm_sub_le (S.Q j y) (S.Q j x),v.near,p.small w,
    S.positive_d _ w.hit.mem]

theorem radius (l : B₀.code i x = u₀) (k : B₀.code j x = u₀) :
    S.r i ≤ 2*S.r j := by
  have b := (Returns.rising p.measured w.hit v.hit
    (p.predict w.hit.mem w.hit.left l) (p.predict v.hit.mem v.hit.left k)
    (p.near w v) (p.long w v g)).1
  have a₀ := S.positive_r _ w.hit.mem
  have a₁ := S.positive_r _ v.hit.mem
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with z|z|z
  · linarith only [p.board.bands _ w.hit.mem _ v.hit.mem z,
      mul_le_mul_of_nonneg_right p.board.big a₀.le,a₀]
  · exact within_band w.hit.mem v.hit.mem z
  linarith only [p.board.bands _ v.hit.mem _ w.hit.mem z,
    mul_le_mul_of_nonneg_right p.board.big a₁.le,a₁,b]

theorem across (l : PinAt S B₀ ε s k x z x) (h : D₁ k ≤ L₁ i x y)
    (a₀ : B₀.code k x = u₀) (a₁ : B₀.code i x = u₀) :
    Move S (Angular.axes B₀.frame u₀) (t k) k x j x := by
  have d := p.limits.high l.hit.mem
  exact Returns.relay_long p.measured l.hit.mem w.hit v.hit
    (p.predict l.hit.mem l.hit.left a₀) (p.predict w.hit.mem w.hit.left a₁)
    (p.near l w) (p.near w v) (p.long w v g)
    (by linarith only [d,h,p.limits.short w.hit,diameter_le p.measured w.hit.mem,p.measured.pt _ l.hit.mem])

end Ready

end
end Voronoi.Powers
