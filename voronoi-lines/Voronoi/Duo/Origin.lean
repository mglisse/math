import Voronoi.Duo.Rows

/-!
# Putting the common ball at the origin of the angular test
-/

namespace Voronoi.Duo

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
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

theorem radius (S : Sample R3 χ) (O : R3) (i : Finset S.label) :
    (S.inUnits O one_pos).r i = S.r i := div_one _

theorem size (f : Model S p) (O : R3) (i : Finset S.label)
    (m : i ∈ (S.inUnits O one_pos).M) : (S.inUnits O one_pos).d i ≤ f.t i :=
  (div_one (S.d i)).trans_le (Shelter.late f m)

theorem shift (b : Frame R3) (O : R3) (h : Stations.OrderAt S b c t i x j y) :
    Stations.OrderAt (S.inUnits O one_pos) b c t i x j y := by
  rw [Stations.orderAt_iff] at h ⊢
  unfold Stations.value at h ⊢
  rwa [radius,Guard.normal_shift,Guard.normal_shift]

theorem Located.pin (a : Located f O T i) (h : f.R.short i = (x,y)) :
    Pin (S.inUnits O one_pos) p.ε T (f.t i) i x y (f.R.x i) := by
  have v : f.R.x i = x := congrArg Prod.fst h
  have z : f.R.y i = y := congrArg Prod.snd h
  subst x y
  let L := S.inUnits O one_pos
  have e := (f.chord a.mem).hit
  have q (b : Bool) : ‖L.Q i (f.R.atEnd b i)‖ ≤ T := by
    unfold L
    rw [Bundle.translated_foot,←dist_eq_norm]
    exact a.near b
  refine ⟨⟨a.mem,e.left,e.right,e.ne⟩,.inl rfl,q false,?_,a.small⟩
  rintro x (rfl|rfl)
  · exact ((L.L _).sizes _).1.trans (q false)
  exact ((L.L _).sizes _).1.trans (q true)

theorem Located.shifted (u : Located f O T i) (a : Advance s T i j) :
    Clearance p.c T ((S.inUnits O one_pos).r i) ((S.inUnits O one_pos).r j)
      (normal (S.inUnits O one_pos) i (f.R.x i)) (normal (S.inUnits O one_pos) j (f.R.x j)) := by
  rw [radius,radius,Guard.normal_shift,Guard.normal_shift]
  exact u.later a

end
end Voronoi.Duo
