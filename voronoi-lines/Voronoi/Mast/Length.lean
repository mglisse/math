import Voronoi.Mast.Band

/-!
# A single length for all three types of short chord
-/

namespace Voronoi.Mast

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
open Bend (Small reach)

/-- The extra displacement caused by the distance to the partner. -/
def offset (f : Model S p) (i : Finset S.label) := f.width i/f.sigma i
def span (f : Model S p) (i : Finset S.label) := max (offset f i) (f.len i)

theorem identity (f : Model S p) (mi : i ∈ S.M) : f.sigma i*offset f i = f.width i :=
  mul_div_cancel₀ _ (f.ps mi).ne'

theorem size (mi : i ∈ S.M) (a : f.R.short j = f.R.short i) :
    Soft.size S i (f.R.x j) (f.R.y j) = f.width i := by
  rw [(f.same_pair a).1,(f.same_pair a).2]
  exact (f.chord mi).first

theorem off (f : Model S p) (mi : i ∈ S.M) : 0 ≤ offset f i := by
  apply nonneg_of_mul_nonneg_right _ (f.ps mi)
  rw [identity f mi,←size mi (show f.R.short i = f.R.short i from rfl)]
  exact norm_nonneg _

theorem pos (f : Model S p) (mi : i ∈ S.M) : 0 < span f i :=
  (f.pl mi).trans_le (le_max_right ..)

theorem small (mi : i ∈ S.M) (x : Small f i) : 10^30*span f i ≤ S.d i := by
  have v : 10^30*offset f i ≤ S.d i := by
    apply le_of_mul_le_mul_left _ (f.ps mi)
    rw [mul_left_comm,identity f mi]
    have w : 0 ≤ f.width i := (show 0 ≤ Soft.size S i (f.R.x i) (f.R.y i)
      from norm_nonneg _).trans (f.chord mi).first.le
    linarith only [w,initial mi x]
  have z : (10:ℝ)^30 ≤ f.Q i^101 :=
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 30 ≤ 300)).trans (f.power mi)).trans
      (le_self_pow₀ (f.one mi) (by decide))
  unfold span
  rw [mul_max_of_nonneg _ _ (by norm_num),max_le_iff]
  exact ⟨v,(mul_le_mul_of_nonneg_right z (f.pl mi).le).trans (f.short mi).le⟩

theorem change (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) :
    offset f j ≤ offset f i+dist (f.pos i) (f.pos j) := by
  have v := Soft.size_shift S i j (f.R.x i) (f.R.y i)
  rw [size mj a,(f.chord mi).first,norm_sub_rev,Bend.match_dist a,dist_comm] at v
  apply le_of_mul_le_mul_left _ (f.ps mi)
  rw [mul_add,identity f mi,sigma a,identity f mj,←sigma a]
  exact v

theorem travel (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) :
    dist (f.pos j) (f.pos i) ≤ 2*(offset f j+offset f i) := by
  apply le_of_mul_le_mul_left _ (f.ps mi)
  rw [mul_left_comm,mul_add,identity f mi,sigma a,identity f mj]
  rw [←sigma a]
  exact f.motion mi mj a

end
end Voronoi.Mast
