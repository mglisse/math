import Voronoi.Bend.Discount

/-!
# Preparing the third visit in the common coarse node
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

theorem fits (mi : i ∈ S.M) (h : f.R.short j = f.R.short i)
    (u : s.coarse k ≤ s.bottom i) :
    Zoom.Fits S i (f.R.x j) (f.R.y j) (s.coarse k).center (20*(s.coarse k).radius) := by
  rw [(f.same_pair h).1,(f.same_pair h).2]
  refine ⟨(f.chord mi).hit,?_,?_⟩
  · rw [norm_sub_rev,←dist_eq_norm]
    change dist _ (point f false i) ≤ _
    linarith only [Dial.inside s mi u false,(s.coarse k).pos]
  rw [norm_sub_rev,←dist_eq_norm]
  change dist _ (point f true i) ≤ _
  linarith only [Dial.inside s mi u true,(s.coarse k).pos]

theorem cap (mi : i ∈ S.M) (mk : k ∈ S.M) (a : f.R.short j = f.R.short i)
    (b : f.R.short j = f.R.short k) : ShortPairs.angle S i k (f.R.x j) ≤ 1 := by
  have u := (f.chord mi).hit.left
  have v := (f.chord mk).hit.left
  rw [←(f.same_pair a).1] at u
  rw [←(f.same_pair b).1] at v
  exact (f.group.cap _ mi _ u _ mk _ v).trans (by linarith only [p.units.narrow])

namespace Step
variable (b : Step s i j)
include b

theorem admit :
    1000*S.r i ≤ S.r j ∨ 1000*S.r j ≤ S.r i ∨
      S.r j ≤ 2*S.r i ∧ (s.coarse i).radius ≤ S.r j*ShortPairs.angle S i j (f.R.x i) := by
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with l|l|l
  · exact .inl (by linarith only [Dial.band f b.mem b.later l,S.positive_r _ b.mem])
  · refine .inr (.inr ⟨Dial.same b.later b.mem l.symm,?_⟩)
    rw [match_angle b.pair]
    by_contra! h
    have d := s.net.f.strict (Node.ht b.high)
    have a : (s.coarse i).radius ≤ (s.narrow i).radius :=
      s.net.f.grow (Node.higher ((s.chain b.mem).2.2.2.2.2.2.1.trans
        (s.chain b.mem).2.2.2.2.2.1))
    have z := (h.le.trans a).trans (le_trans d.le (fast s b.later))
    exact b.free ⟨b.toBoth,l,b.gap,z⟩
  exact .inr (.inl (by linarith only [Dial.band f b.later b.mem l,S.positive_r _ b.later]))

theorem small (h : S.r j*delta f false i j ≤ budget s i) :
    Interior.Clear S j i (f.R.x j) (f.R.y j) := by
  apply b.toBoth.symm.clear
  rw [Dial.flip]
  exact h.trans (b.tiny.trans (fast s b.later))

theorem lengths (r : S.r j ≤ loss s i*S.r i) (h : S.r j*delta f false i j ≤ budget s i) :
    10^6*(length S j (f.R.x j) (f.R.y j)+length S i (f.R.x j) (f.R.y j)) ≤ S.d i := by
  have v := Views.lengths_other (b.small h).toSeen
  rw [match_length b.pair.symm] at v ⊢
  change S.r i*f.len j ≤ 3*S.r j*f.len i at v
  change 10^6*(f.len j+f.len i) ≤ S.d i
  have y : f.len j ≤ 3*(loss s i*f.len i) := by
    apply le_of_mul_le_mul_left _ (S.positive_r _ b.mem)
    linarith only [v,mul_le_mul_of_nonneg_right r (f.pl b.mem).le]
  linarith only [y,minor s b.mem,Dial.short f b.mem,f.pl b.mem]

end Step

end
end Voronoi.Bend
