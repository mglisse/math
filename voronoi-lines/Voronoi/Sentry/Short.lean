import Voronoi.Sentry.Budget

/-!
# Short requests with no witness turn at both ends
-/

namespace Voronoi.Sentry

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
open Beam

namespace Step
variable (b : Step s i j)
include b

theorem turn (r : slack f j*S.r i ≤ S.r j) (e : Bool) : Turn s e i j := by
  apply (Dial.watch b.mem b.later (common b.pair e) b.low).jump s
  linarith only [mul_le_mul_of_nonneg_left b.jump (S.positive_r _ b.mem).le,
    mul_le_mul_of_nonneg_right r (sq_nonneg (S.d i))]

theorem advance (x : ¬ Seen s j) : Compass.AtLeast s (s.coarse i).radius i j := by
  have v := (s.short_travel b.mem).2
  rcases le_total (slack f j*S.r i) (S.r j) with r|r
  · have g := (le_mul_of_one_le_left (S.positive_r _ b.mem).le (freedom f b.later)).trans r
    exact Compass.enough s b.mem b.pair g v (b.turn r)
  have w : ¬ ∀ e, S.r j*delta f e i j ≤ fee s j :=
    fun d => x ⟨i,b.mem,b.later,b.pair,b.near,b.height,b.time,r,d⟩
  push Not at w
  obtain ⟨e,z⟩ := w
  apply Compass.both s b.mem b.later (fun e => Dial.watch b.mem b.later (common b.pair e) b.low)
    r v b.allowance b.charge _ z.le
  have h : (s.coarse j).radius ≤ fee s j := by
    rw [s.basic b.later]
    apply Ticks.grow
    have := approx f b.later
    unfold cap
    omega
  linarith only [Dial.short f b.later,s.scale b.later,h,f.pl b.later]

end Step

theorem test (q : I ⊆ S.M) (x : ∀ i ∈ I, ¬ Seen s i) :
    Compass.Test (s:=s) I s.coarse (fun i j => s.coarse i ≤ s.fine j) := by
  refine ⟨q,fun _ m => (s.short_travel (q m)).2,?_,?_⟩
  · intro i mi j mj _ _ b _ _
    exact (Step.mk b (q mi) (q mj)).advance (x j mj)
  intro i mi j mj k mk b d
  exact (Step.mk b (q mi) (q mj)).cross ⟨d,q mj,q mk⟩

theorem short (z : Compass.Paid p F n₀ n) (eq : levels S.n = n₀) (o : Branches.Traversal w)
    (q : I ⊆ S.M) (x : ∀ i ∈ I, ¬ Seen s i) (r : Finset S.label → s.Cell)
    (u : ∀ i ∈ I, s.coarse i ≤ r i ∧ r i ≤ s.fine i) :
    ∃ b D, Depot.Allowed n₀ n b D ∧ Depot.Repeated I s.coarse r f.R.short w b D :=
  Compass.starts z eq o (test q x) (fun _ m => ⟨(u _ m).2,(s.chain (q m)).2.1⟩)

end
end Voronoi.Sentry
