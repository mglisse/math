import Voronoi.Hinge.Centers

/-!
# One frame per group of central observations
-/

namespace Voronoi.Hinge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {names : ι × ι → Tape.Row s β₁ Unit}
variable {t : Fin m → Fin h} {y₁ : ℝ} {a : Annuli m K}
variable {u₁ v₁ : Fin h} {H₀ B₀ : ℕ} {S₀ : Finset S.label → ℝ}
open Departure

def space := max Tripod.factor (1000*Vane.rate)
theorem big : 10^110 ≤ space := Tripod.large.trans (le_max_left ..)
theorem positive : 1 < space := by linarith only [big]

theorem wide (a : Annuli m space) (i : Fin m) : 10^110*a.core ≤ a.lo i :=
  (mul_le_mul_of_nonneg_right big a.core_pos.le).trans (a.near _)

theorem precise (a : Annuli m space) (i : Fin m) : 10^110*a.core ≤ accuracy*a.lo i := by
  rw [←Tripod.af,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (le_max_left ..) a.core_pos.le).trans (a.near _)) accurate.le

namespace Band
variable (q₀ : Band f zone b E₀ L₁ r₀ u t a y₁)
include q₀

theorem sub (k : V₀ ⊆ E₀) : Band f zone b V₀ L₁ r₀ u t a y₁ :=
  ⟨⟨fun _ _ h => q₀.left _ _ (k h),fun _ _ h => q₀.right _ _ (k h),
    fun _ _ l _ p _ q => q₀.ahead l _ (k p) _ (k q)⟩,
    fun _ p => q₀.core _ (k p),fun _ p => q₀.start _ (k p),fun _ _ p => q₀.range _ _ (k p),
    q₀.order,q₀.diff⟩

theorem group [Fintype ι] (d : Clock s I zone b ε K₀ n)
    (pack : Spatial.Packing R3 (1+1) B₀)
    (go : ∀ F ⊆ E₀, ∀ A ∈ F, ∀ b' : Frame R3, Tripod.Focus f b' (r₀ u A).val →
      (∀ w ∈ F, Kite.angle f false b' (r₀ u w).val ≤ 32*a.core) → Cheap F M) :
    Cheap E₀ (M*(2*(B₀*2))) := by
  refine boxes (mul_pos (by norm_num) a.core_pos) pack (q₀.incident d) ?_
  intro F sub n₁ x
  obtain ⟨A,mA⟩ := n₁
  obtain ⟨b',z⟩ := Tripod.focus f (d.mem (r₀ u A).property)
  refine go F sub A mA b' z ?_
  intro w h
  rw [Kite.angle,z.pole_eq,←dist_eq_norm]
  exact x _ h _ mA

end Band

end
end Voronoi.Hinge
