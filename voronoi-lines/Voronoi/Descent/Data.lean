import Voronoi.Travel.Local
import Voronoi.Flight.Filter

/-!
# A return on a line after a nearby drop in diameter
-/

namespace Voronoi.Descent

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

/-- The maximal allowed shift can depend on the older observation.
The sign must be chosen without knowing where the line will recur. -/
def TravelAt (S : Sample R3 χ) (K D : ℝ) (i : Finset S.label) (x : S.label) (b : Bool) :=
  ∀ j ∈ S.M, x ∈ j → K*S.r i ≤ S.r j → K*dist (S.Q i x) (S.Q j x) ≤ D →
    1000000*S.d i ≤ Travel.orient b (Travel.step S i j x)

/-- A drop from k to i at increasing radii. -/
structure Drop (S : Sample R3 χ) (K : ℝ) (k i : Finset S.label) : Prop where
  old : k ∈ S.M
  new : i ∈ S.M
  rise : K*S.r k ≤ S.r i
  fall : K*S.d i ≤ S.d k
  close : ∃ z ∈ k, ∃ x ∈ i, dist (S.Q k z) (S.Q i x) ≤ 32*S.d k

def Rule (K : ℝ) (S : Sample R3 χ) :=
  ∀ k i, Drop S K k i → ∀ x ∈ i, ∃ b, TravelAt S K (S.d k) i x b

/-- Only the width of the spatial order and the direction at each
contact are needed in the graph tests. -/
structure Plan (S : Sample R3 χ) (c ε η J K : ℝ) (U : R3)
    (w : Finset S.label → ℝ) (sign : Finset S.label → S.label → Bool) : Prop where
  setup : Setup c ε η J
  one : 1 ≤ K
  small : K*c ≤ 1
  high : K ≤ J
  cap : Travel.Cap S U
  bands : BandGap J S
  short : ∀ i ∈ S.M, S.d i ≤ η*w i
  jump : ∀ i ∈ S.M, ∀ j ∈ S.M, 4*w i ≤ w j → ∀ x ∈ i, ∀ y ∈ j,
    dist (S.Q i x) (S.Q j y) ≤ w i → Guard.band S i < Guard.band S j
  advance : ∀ i ∈ S.M, ∀ x ∈ i, TravelAt S K (w i) i x (sign i x)

theorem same_step (S : Sample R3 χ) (Z : R3) (i j : Finset S.label) (x : S.label) :
    Travel.step (S.inUnits Z one_pos) i j x = Travel.step S i j x := by
  have e := Travel.travel (S.inUnits Z one_pos) i j x
  rw [Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right,
    Travel.travel] at e
  have n : (S.L x).u ≠ 0 := norm_ne_zero_iff.mp (by rw [(S.L x).unit]; exact one_ne_zero)
  exact (smul_left_injective ℝ n e).symm

namespace Plan
variable (p : Plan S c ε η J K U w sign)
include p

theorem sub (b : I ⊆ S.M) : Plan (S.within I b) c ε η J K U w sign :=
  ⟨p.setup,p.one,p.small,p.high,⟨p.cap.unit,fun _ e => p.cap.near _ (b e)⟩,
    fun _ e _ m => p.bands _ (b e) _ (b m),fun _ e => p.short _ (b e),
    fun _ e _ m => p.jump _ (b e) _ (b m),
    fun _ e _ h _ m => p.advance _ (b e) _ h _ (b m)⟩

theorem shift (Z : R3) : Plan (S.inUnits Z one_pos) c ε η J K U w sign := by
  let Y := S.inUnits Z one_pos
  have r (k) : Y.r k = S.r k := div_one _
  have d (k) : Y.d k = S.d k := div_one _
  have g (k) : Guard.band Y k = Guard.band S k := congrArg Dyadic.idx (r k)
  change Plan Y c ε η J K U w sign
  refine ⟨p.setup,p.one,p.small,p.high,⟨p.cap.unit,p.cap.near⟩,?_,?_,?_,?_⟩
  · intro i mi j mj
    rw [r,r,g,g]
    exact p.bands _ mi _ mj
  · intro i mi
    rw [d]
    exact p.short _ mi
  · intro i mi j mj h x hx y hy
    rw [g,g,Bundle.translated_foot,Bundle.translated_foot,dist_sub_right]
    exact p.jump _ mi _ mj h _ hx _ hy
  intro i mi x hx j mj hy
  rw [r,r,d,Bundle.translated_foot,Bundle.translated_foot,dist_sub_right,same_step]
  exact p.advance _ mi _ hx _ mj hy

end Plan

end
end Voronoi.Descent
