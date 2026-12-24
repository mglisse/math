import Voronoi.Flight.Linear
import Voronoi.Travel.Count
import Voronoi.Plateaus.Repeat

/-!
# A chord condition for contacts revisited at much larger radii
-/

namespace Voronoi.Flight

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ h ℓ α β γ : ℝ}

/-- Only later witnesses winning on x and lying in the same window matter. -/
structure Return (S : Sample R3 χ) (K T : ℝ) (i j : Finset S.label) (x : S.label) : Prop where
  last : j ∈ S.M
  hit : x ∈ j
  rise : K*S.r i ≤ S.r j
  close : S.r i*‖normal S i x-normal S j x‖ ≤ T
  span : ‖S.Q j x-S.Q i x‖ ≤ T

/-- At each contact one chord controls all returns. It may be different
at different ends, even at the same mark. -/
def ChosenAt (S : Sample R3 χ) (K T : ℝ) (i : Finset S.label) :=
  ∀ x ∈ i, ∃ y ∈ i, ∀ j, Return S K T i j x →
    S.d i ≤ K*‖S.Q i y-S.Q i x‖ ∧
    T*Bundle.gap (S.L y).u (S.L x).u ≤ K*S.d i ∧
    T*width S i x y*S.r i ≤ K*S.r j*S.d i^2

def Chosen (S : Sample R3 χ) (K T : ℝ) := ∀ i ∈ S.M, ChosenAt S K T i

theorem ChosenAt.sub (v : ChosenAt S K T i) (b : I ⊆ S.M) : ChosenAt (S.within I b) K T i := by
  intro x h
  obtain ⟨y,l,q⟩ := v _ h
  exact ⟨y,l,fun j g => q j ⟨b g.last,g.hit,g.rise,g.close,g.span⟩⟩

theorem Chosen.sub (v : Chosen S K T) (b : I ⊆ S.M) : Chosen (S.within I b) K T :=
  fun _ m => (v _ (b m)).sub b

theorem gap_face (x y : Site R3) (N : R3) :
    Bundle.gap (y.face N).u (x.face N).u = Bundle.gap y.u x.u := by
  apply Bundle.gap_change (y.face N).unit (x.face N).unit y.unit x.unit
  rw [(y.face_same N).angle,real_inner_comm (x.face N).u y.u,(x.face_same N).angle,real_inner_comm]

theorem width_eq (S : Sample R3 χ) (i) (x y) :
    width S i x y = ‖(S.L x).residual (S.Q i y)‖ := by
  unfold width
  rw [show S.Q i x = (S.L x).foot (S.X i) from rfl,Bundle.residual]

theorem ChosenAt.face (v : ChosenAt S K T i) (N : R3) :
    ChosenAt (Bundle.orient S N) K T i := by
  let V := Bundle.orient S N
  have f (i) (x) : normal V i x = normal S i x := by
    change (S.r i)⁻¹ • (S.X i-V.Q i x) = (S.r i)⁻¹ • (S.X i-S.Q i x)
    rw [Bundle.orient_Q]
  intro x h
  obtain ⟨y,l,q⟩ := v _ h
  refine ⟨y,l,?_⟩
  intro j g
  have a := g.close
  have c := g.span
  rw [f,f] at a
  rw [Bundle.orient_Q,Bundle.orient_Q] at c
  have d : width V i x y = width S i x y := by
    rw [width_eq,width_eq,Bundle.orient_Q]
    change ‖((S.L x).face N).residual (S.Q i y)‖ = _
    rw [Site.residual,((S.L x).face_same N).foot]
    rfl
  have z : Bundle.gap (V.L y).u (V.L x).u = Bundle.gap (S.L y).u (S.L x).u :=
    gap_face ..
  rw [d,z,Bundle.orient_Q,Bundle.orient_Q]
  exact q _ ⟨g.last,g.hit,g.rise,a,c⟩

theorem Chosen.face (v : Chosen S K T) (N : R3) : Chosen (Bundle.orient S N) K T :=
  fun _ m => (v _ m).face N

theorem gap_small (u : ‖U‖ = 1) (v : ‖V‖ = 1) (w : ‖U-V‖ ≤ 1) :
    Bundle.gap U V = ‖U-V‖ := by
  have a : ‖U-V‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) w 2
  rw [norm_sub_sq_real,u,v] at a
  have b : ‖U-V‖^2 = Bundle.gap U V^2 := by
    rw [Bundle.gap_sq u v,abs_of_nonneg (by linarith only [a] : 0 ≤ inner ℝ U V),
      norm_sub_sq_real,u,v]
    ring
  exact le_antisymm (le_of_sq_le_sq b.ge (norm_nonneg _))
    (le_of_sq_le_sq b.le (Bundle.gap_nonneg _ _))

end
end Voronoi.Flight
