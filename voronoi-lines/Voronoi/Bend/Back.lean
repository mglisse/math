import Voronoi.Bend.Align

/-!
# A return in one band must change the aspect index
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

/-- A later coarse scale and little change of normal.
Only the observation at the later scale needs a motion estimate. -/
structure Back (s : Scene f) (i j : Finset S.label)  : Prop extends Both f i j where
  band : Guard.band S i = Guard.band S j
  gap : 1009*f.q i ≤ 1000*(s.W j-D₀[i])
  angle : S.r j*delta f false i j ≤ reach f j 850

namespace Back
variable (b : Back s i j)
include b

theorem right : S.r j*delta f false j i ≤ reach f j 850 := by
  rw [Dial.flip]
  exact b.angle

theorem near : 10000*dist (f.pos i) (f.pos j) ≤ S.d j :=
  b.toBoth.symm.small b.right (Dial.same b.mem b.later b.band)

theorem shift : f.len i ≤ 6*f.len j := by
  have v := (b.toBoth.symm.clear b.right).length_ratio
  rw [match_length b.pair.symm] at v
  change S.r j*f.len i ≤ 3*S.r i*f.len j at v
  apply le_of_mul_le_mul_left _ (S.positive_r _ b.later)
  linarith only [v,mul_le_mul_of_nonneg_right (Dial.same b.mem b.later b.band) (f.pl b.later).le]

theorem strict : i ≠ j := by
  rintro rfl
  have v := b.gap
  have w := f.w b.mem s.offset
  have := f.enough b.mem
  unfold Scene.W at v
  omega

theorem time : Ticks.tick (f.t i) < s.W j := by
  have h : Ticks.tick (f.t i) ≤ D₀[i]+f.q i+1 := (f.raised b.mem).2
  have := b.gap
  have := f.enough b.mem
  omega

theorem below (c : Shelter.Clean f) : 1000*(D₀[j]-D₀[i]) < 1005*f.q i := by
  by_contra! h
  apply c i b.mem j b.later
  refine ⟨b.pair,b.band,h,by linarith only [b.near,S.positive_d _ b.later],?_⟩
  have v := Bend.gap f b.later (by decide : (850:ℤ) < 900)
  norm_num at v
  linarith only [v,limit f b.later,b.angle,pos f j 850]

theorem index (c : Shelter.Clean f) : Ticks.index (f.q i) < Ticks.index (f.q j) := by
  have h := b.below c
  have v := b.gap
  have w := (f.w b.later s.offset).2
  have := f.enough b.mem
  unfold Scene.W at v
  rcases lt_trichotomy (Ticks.index (f.q i)) (Ticks.index (f.q j)) with l|l|l
  · exact l
  · have := s.chart.close b.later b.mem l.symm
    omega
  have q := s.chart.distant b.later b.mem l
  norm_num at q
  omega

end Back

end
end Voronoi.Bend
