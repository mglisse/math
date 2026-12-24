import Voronoi.Bend.Three

/-!
# Turning at both ends using one later visit
-/

namespace Voronoi.Bend

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
variable {a₁' b₁' : ℤ}

theorem enough (s : Scene f) (mi : i ∈ S.M) : (s.coarse i).radius ≤ reach f i 900 :=
  (fast s mi).trans (sooner f mi (by decide : (850:ℤ) ≤ 900))

namespace Step
variable (b : Step s i j) (c₁ : Step s j k)
include b

theorem allowance : 10^12*(20*(s.coarse i).radius)*budget s i ≤ S.d i*(s.coarse j).radius := by
  unfold budget
  linarith only [b.room,mul_pos (s.coarse i).pos (bill_pos s b.mem)]

theorem fitted :
    10^7*Chords.slope S (f.R.x j) (f.R.y j)*(20*(s.coarse i).radius)*budget s i ≤
      S.d i*length S j (f.R.x j) (f.R.y j) := by
  have v := mul_le_mul_of_nonneg_left (enough s b.later) (S.positive_d _ b.mem).le
  have h := mul_le_mul_of_nonneg_left (b.allowance.trans v) (f.ps b.later).le
  change 10^7*f.sigma j*(20*(s.coarse i).radius)*budget s i ≤ S.d i*f.len j
  linarith only [h,mul_le_mul_of_nonneg_left (leave b.later b.second) (S.positive_d _ b.mem).le,
    mul_pos (S.positive_d _ b.mem) (f.pl b.later)]

include c₁

theorem third (g : s.coarse i ≤ s.bottom k) (r : S.r j ≤ loss s i*S.r i)
    (h : S.r j*delta f false i j ≤ budget s i) (e : Bool) :
    Watch f e i j (S.d i) := by
  have w := (s.net.f.grow (Node.higher c₁.high.le))
  have z : (s.coarse j).radius ≤ (s.coarse k).radius := by
    exact (s.net.f.grow (Node.higher ((s.chain b.later).2.2.2.2.2.2.1.trans
      (s.chain b.later).2.2.2.2.2.1))).trans w
  have t : S.r j*ShortPairs.angle S j i (f.R.x j) ≤ budget s i := by
    rw [match_angle b.pair.symm,Dial.flip]
    exact h
  have v := Passes.advance f.measured (ready b.later b.second)
    (match_ready c₁.later c₁.second c₁.pair) (b.small h).toSeen
    (fits b.mem b.pair.symm (Dial.branch s b.mem)) (fits c₁.later c₁.pair g)
    (cap b.mem c₁.later b.pair.symm c₁.pair)
    (by linarith only [s.scale b.mem,(s.coarse i).pos]) (b.lengths r h) t b.fitted
    b.allowance (s.coarse j).pos (enough s b.later) (z.trans (enough s c₁.later)) c₁.admit
  refine ⟨b.mem,b.later,common b.pair e,le_rfl,?_⟩
  rw [dist_comm,dist_eq_norm]
  unfold Dial.point
  rw [common b.pair e]
  cases e
  · exact v.1
  exact v.2

theorem advance (g : s.coarse i ≤ s.bottom k) :
    Compass.AtLeast s (s.coarse i).radius i j := by
  rcases le_total (loss s i*S.r i) (S.r j) with r|r
  · exact b.jump r
  rcases le_total (budget s i) (S.r j*delta f false i j) with h|h
  · exact b.turn r h
  have z := b.grow h
  have y : S.r i ≤ S.r j := by linarith only [Dial.band f b.mem b.later z,S.positive_r _ b.mem]
  exact Compass.enough s b.mem b.pair y (s.short_travel b.mem).2
    (fun e => (b.third c₁ g r h e).band s z)

end Step

end
end Voronoi.Bend
