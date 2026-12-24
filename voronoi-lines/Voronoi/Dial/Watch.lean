import Voronoi.Dial.Measure

/-!
# A fixed axis for each short role and both station tests
-/

namespace Voronoi.Dial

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

def point (f : Model S p) (e : Bool) (i : Finset S.label) := S.Q i (f.R.atEnd e i)
def pole (f : Model S p) (e : Bool) (i : Finset S.label) := normal S i (f.R.atEnd e i)
def delta (f : Model S p) (e : Bool) (i j : Finset S.label) :=
  ‖pole f e i-pole f e j‖

theorem flip (f : Model S p) (e : Bool) (i j : Finset S.label) :
    delta f e i j = delta f e j i := norm_sub_rev .. 

theorem nonneg (f : Model S p) (e : Bool) (i j : Finset S.label) :
    0 ≤ delta f e i j := norm_nonneg _

theorem role (f : Model S p) (m : i ∈ S.M) (e : Bool) : f.R.atEnd e i ∈ i :=
  (f.roles.both m e).left

theorem common (a : f.R.short i = f.R.short j) (e : Bool) :
    f.R.atEnd e i = f.R.atEnd e j := by
  cases e
  · exact (f.same_pair a).1
  exact (f.same_pair a).2

def axis (s : Scene f) (e : Bool) := Angular.axes s.signed.frame (s.signed.sense e)
def value (s : Scene f) (e : Bool) (i : Finset S.label) :=
  Stations.value S (axis s e) i (f.R.atEnd e i)

def Turn (s : Scene f) (e : Bool) (i j : Finset S.label) :=
  Stations.Turn S i j (f.R.atEnd e i) (axis s e) (f.t i)

theorem signs (s : Scene f) (m : i ∈ S.M) (e : Bool) :
    Strides.Predicts S s.signed.frame f.t i (f.R.atEnd e i) (s.signed.sense e) := by
  obtain ⟨W,q,d⟩ := s.signed.sign i m e
  rw [←d]
  exact fun _ _ _ a => a.compare q s.signed.caps f.group

structure Watch (f : Model S p) (e : Bool) (i j : Finset S.label) (D : ℝ) : Prop where
  mem : i ∈ S.M
  later : j ∈ S.M
  shared : f.R.atEnd e i = f.R.atEnd e j
  size : S.d i ≤ D
  shift : 10*dist (point f e j) (point f e i) ≤ D

def discount (S : Sample R3 χ) (i j : Finset S.label) (D : ℝ) :=
  S.r j*S.d i^2/D^2

namespace Watch
variable (h : Watch f e i j D)
include h

theorem pd : 0 < D := (S.positive_d _ h.mem).trans_le h.size

theorem reading : Strides.Range S i j (f.R.atEnd e i) D (discount S i j D) := by
  refine ⟨h.mem,role f h.mem e,h.later,h.shared.symm ▸ role f h.later e,
    h.size,?_,div_mul_cancel₀ _ (sq_pos_of_pos h.pd).ne'⟩
  have v := h.shift
  unfold point at v
  rwa [dist_eq_norm,←h.shared] at v

theorem apply (s : Scene f)
    (t : Stations.Large (S.r i) (discount S i j D) (f.t i) (delta f e i j)) :
    Turn s e i j := by
  apply signs s h.mem e h.reading
  unfold delta pole at t
  rwa [←h.shared] at t

theorem jump (s : Scene f) (g : 10^6 * S.r i * D^2 ≤ S.r j*S.d i^2) :
    Turn s e i j := by
  apply h.apply s
  apply Or.inl
  rw [discount,le_div_iff₀ (sq_pos_of_pos h.pd)]
  norm_num at g
  exact g

theorem large (s : Scene f) (a : 10^9*f.t i ≤ S.r i*delta f e i j)
    (b : 10^9*cost f i D ≤ S.r j*delta f e i j) : Turn s e i j := by
  apply h.apply s
  apply Or.inr
  norm_num at a b
  refine ⟨a,?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.pd)
  have z := mul_le_mul_of_nonneg_right b (sq_nonneg (S.d i))
  rw [mul_assoc,exact f h.mem] at z
  rw [mul_right_comm (discount ..),h.reading.scaled]
  linarith only [z]

end Watch

end
end Voronoi.Dial
