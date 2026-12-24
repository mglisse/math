import Voronoi.Mast.Names

/-!
# Ordering H between separated groups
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

/-- In the last case the order reverses. -/
def Mode (f : Model S p) (i : Finset S.label) : Option Bool → Prop
  | none => f.len i ≤ 10*f.width i
  | some false => offset f i ≤ 10^4*f.len i
  | some true => 10*f.width i ≤ f.len i ∧ 10^4*f.len i ≤ offset f i

theorem mode (f : Model S p) (i) : ∃ t, Mode f i t := by
  rcases le_total (f.len i) (10*f.width i) with h|h
  · exact ⟨none,h⟩
  rcases le_total (offset f i) (10^4*f.len i) with l|l
  · exact ⟨some false,l⟩
  exact ⟨some true,h,l⟩

theorem span_le (f : Model S p) (mi : i ∈ S.M) : span f i ≤ f.H i := by
  apply max_le
  · exact div_le_div_of_nonneg_right f.transverse (f.ps mi).le
  have v := mul_le_mul_of_nonneg_left (f.tiny_angle mi) (f.ratio mi).le
  rw [f.identity mi] at v
  linarith only [v,f.ratio mi]

theorem far (mi : i ∈ S.M) (mj : j ∈ S.M) (v : Mode f i none)
    (w : 10^7*span f i < span f j) : f.H i < f.H j := by
  have b : f.H i ≤ 10*offset f i := by
    apply le_of_mul_le_mul_right _ (f.ps mi)
    rw [f.identity mi,mul_assoc,mul_comm (offset ..),identity f mi]
    exact v
  linarith only [b,pos f mi,w,span_le f mj,show offset f i ≤ span f i from le_max_left ..]

theorem direct (mi : i ∈ S.M) (mj : j ∈ S.M) (h : f.R.short i = f.R.short j)
    (v : Mode f j (some false)) (w : 10^7*span f i < span f j) : f.H i < f.H j := by
  have g : span f j ≤ 10^4*f.len j := max_le v (by linarith only [f.pl mj])
  apply lt_of_mul_lt_mul_right _ (f.ps mi).le
  rw [f.identity mi,sigma h,f.identity mj]
  linarith only [w,g,pos f mi,show f.len i ≤ span f i from le_max_right ..]

theorem reversed (mi : i ∈ S.M) (mj : j ∈ S.M) (x : Small f i) (h : f.R.short i = f.R.short j)
    (a : Mode f i (some true)) (b : Mode f j (some true))
    (w : 10^7*span f i < span f j) : f.H j < f.H i := by
  obtain ⟨_,u⟩ := a
  obtain ⟨y,v⟩ := b
  have g : span f j = offset f j := max_eq_left (by linarith only [v,f.pl mj])
  rw [g] at w
  have z : offset f i ≤ span f i := le_max_left ..
  have r := hit mi h.symm
  have q := (f.chord mj).hit
  apply lt_of_mul_lt_mul_right _ (f.ps mj).le
  rw [f.identity mj,←sigma h,f.identity mi,←Bend.match_length h.symm]
  apply Offsets.reversed (B:=offset f i) f.measured q r
  · rw [(f.chord mj).first]
    exact y
  · rw [(f.chord mj).first]
    change 10000*f.sigma j*f.len j ≤ f.width j
    rw [←identity f mj]
    linarith only [mul_le_mul_of_nonneg_left v (f.ps mj).le]
  · rw [Bend.match_length h.symm]
    linarith only [u,f.pl mi]
  · rw [size mi h.symm,←identity f mi,sigma h]
    rfl
  · rw [size mi h.symm,(f.chord mj).first]
    change 1000000*f.width i ≤ f.width j
    rw [←identity f mi,←identity f mj,sigma h,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [w,z,pos f mi]) (f.ps mj).le
  · linarith only [small mi x,z,pos f mi]
  · linarith only [f.group.small _ mi,p.units.narrow,f.pa mi]
  · intro l m
    linarith only [f.group.dir _ mi _ m _ mi _ r.left,p.units.narrow]
  · exact (f.group.cap _ mj _ q.left _ mi _ r.left).trans (by linarith only [p.units.narrow])
  rw [Bend.match_length h.symm]
  change 10000000*f.len i ≤ f.sigma j*f.t i
  rw [←sigma h]
  linarith only [bound mi x,f.pl mi]

end
end Voronoi.Mast
