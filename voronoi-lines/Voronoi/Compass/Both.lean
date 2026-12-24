import Voronoi.Compass.Charge

/-!
# A reusable turn test at both contacts of a short pair
-/

namespace Voronoi.Compass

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
open Duo
variable {q₀ t₀ r₂ : Finset S.label → s.Cell}
variable {step : Finset S.label → Finset S.label → Prop}
variable {h : ℕ}
variable {c₀ : Settings p}

theorem enough (s : Scene f) (mi : i ∈ S.M) (a : f.R.short i = f.R.short j) (b : S.r i ≤ S.r j) (v : A ≤ f.t i)
    (z : ∀ e, Turn s e i j) : AtLeast s A i j := by
  refine ⟨z,?_⟩
  intro e
  have g := mul_le_mul_of_nonneg_right b (Dial.nonneg f e i j)
  linarith only [v,(z e).amount (common a e),g,f.pt mi]

theorem switch (f : Model S p) (mi : i ∈ S.M) (e e' : Bool) :
    S.r i * ‖pole f e i-pole f e' i‖ ≤ 2*f.len i := by
  unfold pole
  rw [same_station mi,← dist_eq_norm,two_mul]
  exact (dist_triangle_right _ _ (f.pos i)).trans
    (add_le_add (difference f e' i) (difference f e i))

theorem transfer (f : Model S p) (mi : i ∈ S.M) (mj : j ∈ S.M) (e e' : Bool)
    (b : S.r j ≤ M*S.r i) :
    S.r j*delta f e' i j ≤ 2*M*f.len i + S.r j*delta f e i j + 2*f.len j := by
  have pm := pos_of_mul_pos_left ((S.positive_r _ mj).trans_le b) (S.positive_r _ mi).le
  have v : delta f e' i j ≤ ‖pole f e' i-pole f e i‖ + delta f e i j +
      ‖pole f e j-pole f e' j‖ := by
    unfold delta
    exact (norm_sub_le_norm_sub_add_norm_sub _ (pole f e j) _).trans
      (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ (pole f e i) _) _)
  linarith only [mul_le_mul_of_nonneg_left v (S.positive_r _ mj).le,
    mul_le_mul_of_nonneg_right b (norm_nonneg (pole f e' i-pole f e i)),
    mul_le_mul_of_nonneg_left (switch f mi e' e) pm.le,switch f mj e e']

theorem both (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (w : ∀ e, Watch f e i j D)
    (b : S.r j ≤ M*S.r i) (v : A ≤ f.t i)
    (l : 10^10*M*f.t i ≤ B) (u : 10^10*Dial.cost f i D ≤ B)
    (z : 100*f.len j ≤ B) (h : B ≤ S.r j*delta f e' i j) :
    AtLeast s A i j := by
  have pm := pos_of_mul_pos_left ((S.positive_r _ mj).trans_le b) (S.positive_r _ mi).le
  have g := Dial.lower f mi (w false).size
  have r (e) : B ≤ 2*(S.r j*delta f e i j) := by
    have q : f.len i ≤ f.t i :=
      (by linarith only [Dial.short f mi,Shelter.late f mi,f.pl mi])
    linarith only [h,transfer f mi mj e e' b,l,z,
      mul_le_mul_of_nonneg_left q pm.le,mul_pos pm (f.pt mi)]
  refine ⟨fun e => (w e).large s ?_ ?_,?_⟩
  · apply le_of_mul_le_mul_left _ pm
    linarith only [mul_le_mul_of_nonneg_right b (Dial.nonneg f e i j),
      l,r e,mul_pos pm (f.pt mi)]
  · linarith only [r e,u,g,f.pt mi]
  intro e
  linarith only [v,g,u,r e,f.pt mi]

end
end Voronoi.Compass
