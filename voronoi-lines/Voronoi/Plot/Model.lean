import Voronoi.Needle.Plan
import Voronoi.Canopy.Choose
import Voronoi.Ticks.Scales
import Voronoi.Leaps.Together

/-!
# A marked sample with a freely chosen aspect cutoff
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r s c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}

/-- The cutoff can be increased after all constants in the graph
tests are fixed. It is measured in integer base-sixteen levels. -/
structure Parameters (χ : Option ℕ) where
  angles : Angles χ
  c : ℝ
  J : ℝ
  ε : ℝ
  η : ℝ
  units : Rising.Units angles c ε η J 1
  bands : 10^16 ≤ J
  depth : ℤ
  large : 10^30 ≤ depth

def Parameters.cut (p : Parameters χ) := Ticks.pow16 p.depth

/-- Only triples not handled by the length, slope or width estimates
enter this part of the proof. -/
structure Model (S : Sample R3 χ) (p : Parameters χ) where
  a : Finset S.label → ℝ
  t : Finset S.label → ℝ
  R : Trio (Finset S.label) S.label
  data : Needle.Data S p.c p.J p.cut (10^40) 101 a t R

variable {p : Parameters χ}

namespace Model
variable (f : Model S p)

def sub (j : I ⊆ S.M) : Model (S.within I j) p :=
  ⟨f.a,f.t,f.R,f.data.sub j⟩

def Q (i : Finset S.label) := (f.a i)⁻¹
def height (i : Finset S.label) := f.a i*S.d i
def pos (i : Finset S.label) := S.Q i (f.R.x i)
def len (i : Finset S.label) := length S i (f.R.x i) (f.R.y i)
def sigma (i : Finset S.label) := Chords.slope S (f.R.x i) (f.R.y i)
def width (i : Finset S.label) := Powers.width S i (f.R.x i) (f.R.y i)
def H (i : Finset S.label) := f.len i/f.sigma i
def q (i : Finset S.label) := Ticks.tick (f.Q i)

theorem group : Group S p.c p.J f.a f.t := f.data.group
theorem measured : Measurements S f.a f.t := f.group.toMeasurements
theorem roles : Needle.Roles S f.a 101 (10^40) f.R := f.data.roles
theorem chord (m : i ∈ S.M) :
    Needle.Chord S f.a 101 (10^40) i (f.R.x i) (f.R.y i) := f.roles.short _ m
theorem pa (m : i ∈ S.M) : 0 < f.a i := f.group.pa _ m
theorem pt (m : i ∈ S.M) : 0 < f.t i := f.group.pt _ m
theorem pq (m : i ∈ S.M) : 0 < f.Q i := inv_pos.mpr (f.pa m)
theorem ph (m : i ∈ S.M) : 0 < f.height i := mul_pos (f.pa m) (S.positive_d _ m)
theorem pl (m : i ∈ S.M) : 0 < f.len i := length_pos (f.chord m).hit
theorem qa (m : i ∈ S.M) : f.Q i*f.a i = 1 := inv_mul_cancel₀ (f.pa m).ne'
theorem time (m : i ∈ S.M) : f.Q i*S.d i = f.t i := by
  rw [f.group.size _ m,mul_left_comm,f.qa m,mul_one]

theorem aspect (m : i ∈ S.M) : p.cut ≤ f.Q i :=
  le_of_mul_le_mul_right (by rw [f.qa m]; exact f.data.high i m) (f.pa m)
theorem high (m : i ∈ S.M) : p.depth ≤ f.q i := Ticks.high (f.aspect m)
theorem large (m : i ∈ S.M) : 10^30 ≤ f.q i := p.large.trans (f.high m)
theorem enough (m : i ∈ S.M) : 1099511627776 ≤ f.q i := by
  have v := f.large m
  norm_num at v
  omega

theorem power (m : i ∈ S.M) : 10^300 ≤ f.Q i := by
  have a : (10:ℝ)^300 ≤ Ticks.pow16 300 :=
    by
      have e : Ticks.pow16 300 = (16:ℝ)^(300:ℕ) := by
        exact zpow_natCast _ (300:ℕ)
      rw [e]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact a.trans (Ticks.above (f.pq m) (by change 300 ≤ f.q i; have := f.enough m; omega))

theorem small (m : i ∈ S.M) : 10^300*f.a i ≤ 1 :=
  (mul_le_mul_of_nonneg_right (f.power m) (f.pa m).le).trans_eq (f.qa m)

theorem raised (m : i ∈ S.M) :
    Ticks.tick (S.d i) + f.q i ≤ Ticks.tick (f.t i) ∧
    Ticks.tick (f.t i) ≤ Ticks.tick (S.d i) + f.q i + 1 := by
  have := Ticks.mul (f.pq m) (S.positive_d _ m)
  rw [f.time m,add_comm (Ticks.tick _)] at this
  exact this

theorem lowered (m : i ∈ S.M) :
    Ticks.tick (S.d i) - f.q i - 1 ≤ Ticks.tick (f.height i) ∧
    Ticks.tick (f.height i) ≤ Ticks.tick (S.d i) - f.q i := by
  have h := Ticks.mul (f.pq m) (f.ph m)
  rw [height,←mul_assoc,f.qa m,one_mul] at h
  unfold height q
  omega

end Model

end
end Voronoi.Plot
