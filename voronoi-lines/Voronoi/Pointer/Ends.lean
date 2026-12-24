import Voronoi.Pointer.Stable

/-!
# Selecting a strong end on a short edge
-/

namespace Voronoi.Pointer

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem ends (mi : i ∈ S.M) (h : Bend.Big f i) (x : Stations.Caps S b) (y : |γ| = 1)
    (s : Steering.Scale (ball f false mi) (site f (!false) i) (f.width i) K) :
    allowance f i K ≤ 10^6 * f.len i ∨ ∃ e, Strong f b e mi K γ := by
  have g : Steering.rate (ball f false mi) (site f (!false) i) ≤ 100 * K := by
    have d := s.covers
    change Steering.gap (site f false i) (site f (!false) i) ≤ K at d
    rw [partner] at d
    rw [ratio f mi false]
    linarith only [bounded mi h,d,s.positive]
  rcases s.ends (pair f mi false) (cap f mi false x) g y with a|a|a
  · rw [←measure f mi false,←gap f mi false]
    exact .inl a
  · exact .inr ⟨false,a⟩
  exact .inr ⟨true,a⟩

theorem scalar_ends (mi : i ∈ S.M) (h : Uses f .middle i) (x : Stations.Caps S b) :
    basic f i ≤ 10^6 * f.len i ∨ ∃ e, Strong f b e mi (f.sigma i) 1 :=
  ends mi h.1 x (by norm_num) (scale f mi false)

theorem precise_ends (mi : i ∈ S.M) (h : Uses f .stable i)
    (lo : 10^16*angle f i ≤ α) (hi : α ≤ 10^60*theta f i)
    (x : Stations.Caps S b) (y : |γ| = 1) :
    allowance f i (slope f i α) ≤ 10^6 * f.len i ∨ ∃ e, Strong f b e mi (slope f i α) γ := by
  have r := (stable mi h lo hi false).scale (pair f mi false).tie (wd f mi false)
  rw [slope_eq] at r
  exact ends mi (big mi h (by decide)) x y r

end
end Voronoi.Pointer
