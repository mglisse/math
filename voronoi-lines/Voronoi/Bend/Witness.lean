import Voronoi.Bend.Back

/-!
# A common witness criterion for the two cases of H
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

theorem price (s : Scene f) (mj : j ∈ S.M) :
    10^10*reach f j 991 ≤ Sentry.fee s j := by
  have z : (10:ℝ)^10 ≤ Ticks.pow16 10 := by norm_num [Ticks.pow16]
  apply (mul_le_mul_of_nonneg_right z (pos f j 991).le).trans
  unfold reach Sentry.fee
  rw [←Ticks.add,Ticks.le]
  have := s.order mj
  have := Sentry.approx f mj
  have := f.enough mj
  unfold level Sentry.cap
  omega

theorem witness (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (b : Guard.band S i = Guard.band S j) (idx : Ticks.index (f.q i) < Ticks.index (f.q j))
    (lim : 1000*(D₀[j]-D₀[i]) < 1005*f.q i)
    (h : ∀ e, dist (point f e i) (point f e j) ≤ S.d j)
    (t : f.t i ≤ reach f j 991) (ang : S.r j*delta f false i j ≤ 1000*reach f j 991) :
    Sentry.Seen s j := by
  have d := s.chart.distant mi mj idx
  norm_num at d
  have y := Sentry.approx f mj
  have p := f.enough mj
  have q := f.enough mi
  have w := price s mj
  have o := Dial.same mj mi b.symm
  have z := pos f j 991
  refine ⟨i,mi,mj,a,fun e => by linarith only [h e,s.scale mj,(s.coarse j).pos],?_,?_,?_,?_⟩
  · have := f.w mj s.offset
    have v := f.lowered mi
    unfold Scene.W
    unfold Model.diam at lim this
    omega
  · apply Ticks.low _ (f.pt mi)
    change f.t i < Sentry.fee s j
    linarith only [t,w,z]
  · have l : 2 ≤ Sentry.slack f j := by
      apply (by norm_num [Ticks.pow16] : (2:ℝ) ≤ Ticks.pow16 1).trans
      exact Ticks.grow (by omega)
    exact o.trans (mul_le_mul_of_nonneg_right l (S.positive_r _ mi).le)
  intro e
  have l := (s.scale mj).le.trans ((fast s mj).trans
    (sooner f mj (by decide : (850:ℤ) ≤ 991)))
  linarith only [w,t,l,Dial.short f mi,Dial.short f mj,Shelter.late f mi,
    Compass.transfer f mi mj false e o,ang,z]

theorem Back.seen (b : Back s i j) (u : Shelter.Clean f) : Sentry.Seen s j := by
  apply witness s b.mem b.later b.pair b.band (b.index u) (b.below u)
  · intro e
    linarith only [movement f e i j,b.near,b.shift,Dial.short f b.later,f.pl b.later]
  · apply le_of_lt
    apply Ticks.below
    have := b.time
    have := f.w b.later s.offset
    have := f.enough b.later
    unfold Scene.W at *
    unfold level
    omega
  linarith only [b.angle,sooner f b.later (by decide : (850:ℤ) ≤ 991),pos f j 991]

theorem local_back (s : Scene f) (I : Finset (Finset S.label)) :
    Revisits.Localized I f.R.short (Guard.band S) (Back s) :=
  fun _ _ _ _ b => ⟨b.pair,b.band,b.strict⟩

end
end Voronoi.Bend
