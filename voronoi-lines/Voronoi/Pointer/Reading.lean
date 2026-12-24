import Voronoi.Pointer.Maximum

/-!
# Nonvanishing of the short readings outside the low range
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

theorem big (mi : i ∈ S.M) (x : Uses f zone i) (h : zone ≠ .low) : Bend.Big f i := by
  cases zone
  · contradiction
  · exact x.1
  have l := Bend.sooner f mi (by decide : (950:ℤ) ≤ 1000)
  exact (l.trans (Bend.pressure f mi)).trans
    ((le_mul_of_one_le_left (f.pt mi).le (by norm_num [Batch.cutoff] : 1 ≤ Batch.cutoff)).trans x)

theorem thin_width (mi : i ∈ S.M) (g : Bend.Big f i) : 10^8 * f.width i ≤ f.len i := by
  apply le_of_mul_le_mul_left _ (S.positive_d _ mi)
  have w := mul_le_mul_of_nonneg_right (Bend.starts f mi) (nw f mi)
  linarith only [Bend.width mi g,w]

theorem lower (mi : i ∈ S.M) (g : Bend.Big f i) (e : Bool) :
    angle f i ≤ 2*|reading f e i| := by
  have l := (ball f e mi).read_lower (v:=site f (!e) i) (by
    rw [gap]
    linarith only [thin_width mi g,wd f mi e,nw f mi])
  rw [gap] at l
  change f.len i ≤ 2*(S.r i*|reading f e i|) at l
  rw [angle,div_le_iff₀ (S.positive_r _ mi)]
  linarith only [l]

theorem upper (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    |reading f e i| ≤ angle f i :=
  (Steering.abs_le_rate (ball f e mi) (site f (!e) i)).trans_eq (ratio f mi e)

end
end Voronoi.Pointer
