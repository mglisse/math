import Voronoi.Bend.Witness

/-!
# A step between disjoint narrow paths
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

def bill (s : Scene f) (i : Finset S.label) :=
  Dial.cost f i (1000*(s.coarse i).radius)

def budget (s : Scene f) (i : Finset S.label) := 10^18*bill s i

theorem bill_pos (s : Scene f) (mi : i ∈ S.M) : 0 < bill s i :=
  Dial.positive f mi (mul_pos (by norm_num) (s.coarse i).pos)

theorem base (s : Scene f) (mi : i ∈ S.M) : f.t i ≤ bill s i :=
  Dial.lower f mi (by linarith only [s.scale mi,(s.coarse i).pos])

structure Step (s : Scene f) (i j : Finset S.label) : Prop extends Both f i j where
  low : s.coarse i ≤ s.bottom j
  high : s.coarse j < s.narrow i
  free : ¬ Back s i j

namespace Step
variable (b : Step s i j)
include b

theorem levels : f.narrow i < s.W j := by
  have v := s.net.f.strict (Node.ht b.high)
  change (s.narrow i).radius < (s.coarse j).radius at v
  rwa [s.top b.mem,s.basic b.later,Ticks.lt] at v

theorem gap : 1009*f.q i ≤ 1000*(s.W j-D₀[i]) := by
  have v := b.levels
  unfold Model.narrow at v
  have := f.enough b.mem
  omega

theorem watch (e) : Watch f e i j (1000*(s.coarse i).radius) :=
  Dial.watch b.mem b.later (common b.pair e) b.low

/-- Room for the extra factor W / d in the three-visit test. -/
theorem room :
    10^40*((s.coarse i).radius*bill s i) < S.d i*(s.coarse j).radius := by
  have z : (10:ℝ)^40 ≤ Ticks.pow16 40 := by norm_num [Ticks.pow16]
  apply Ticks.jump (mul_pos (s.coarse i).pos (bill_pos s b.mem))
    (mul_pos (S.positive_d _ b.mem) (s.coarse j).pos) z
  have v := Ticks.mul (s.coarse i).pos (bill_pos s b.mem)
  have w := Ticks.mul (S.positive_d _ b.mem) (s.coarse j).pos
  have a : Ticks.tick (s.coarse i).radius = s.W i := by rw [s.basic b.mem,Ticks.exact_level]
  have r : Ticks.tick (s.coarse j).radius = s.W j := by rw [s.basic b.later,Ticks.exact_level]
  have t : Ticks.tick (bill s i) ≤ 2*s.W i-D₀[i]+f.q i+10 := Dial.uniform s b.mem
  have := b.gap
  have := f.enough b.mem
  have l : 16777216*(s.W i-D₀[i]) < f.q i := (f.w b.mem s.offset).2
  change D₀[i]+_ ≤ _ ∧ _ at w
  omega

theorem high_price : 10^40*bill s i ≤ (s.coarse j).radius := by
  apply le_of_mul_le_mul_left _ (S.positive_d _ b.mem)
  linarith only [b.room,mul_le_mul_of_nonneg_right (s.scale b.mem).le (bill_pos s b.mem).le]

theorem tiny : budget s i ≤ (s.coarse j).radius := by
  unfold budget
  linarith only [b.high_price,bill_pos s b.mem]

theorem grow (h : S.r j*delta f false i j ≤ budget s i) :
    Guard.band S i < Guard.band S j := by
  have z := h.trans (b.tiny.trans (fast s b.later))
  apply lt_of_le_of_ne
  · rw [Dial.flip] at z
    exact b.toBoth.symm.radius z
  exact fun a => b.free ⟨b.toBoth,a,b.gap,z⟩

end Step

end
end Voronoi.Bend
