import Voronoi.Bearing.Bound

/-!
# Taking the axis and pole from one actual contact
-/

namespace Voronoi.Vane

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {g : Frame R3} {C D H L : ℝ} {a₁ a₂ : Fin n → ℝ}

def rotate (f : Frame R3) : Frame R3 where
  N := f.T
  T := f.e
  e := f.N
  normN := f.normT
  normT := f.norme
  norme := f.normN
  NT := f.Te
  Ne := f.TN
  Te := f.eN
  split x := (f.split x).trans (by abel)

def turn (f : Frame R3) (r : Bool) : Frame R3 :=
  if r then f else {
    N := f.N
    T := -f.T
    e := f.e
    normN := f.normN
    normT := (norm_neg _).trans f.normT
    norme := f.norme
    NT := by simp [f.NT]
    Ne := f.Ne
    Te := by simp [f.Te]
    split := fun x => by simpa only [inner_neg_right,neg_smul,smul_neg,neg_neg] using f.split x }

@[simp] theorem turn_N (f : Frame R3) (r : Bool) : (turn f r).N = f.N := by cases r <;> rfl
@[simp] theorem turn_e (f : Frame R3) (r : Bool) : (turn f r).e = f.e := by cases r <;> rfl

def face (f : Frame R3) (N : R3) := decide (0 ≤ inner ℝ N f.T)

theorem forward (f : Frame R3) (N : R3) : 0 ≤ inner ℝ N (turn f (face f N)).T := by
  by_cases h : 0 ≤ inner ℝ N f.T
  · rw [face,decide_eq_true h]
    exact h
  rw [face,decide_eq_false h]
  change 0 ≤ inner ℝ N (-f.T)
  rw [inner_neg_right]
  exact neg_nonneg_of_nonpos (not_le.mp h).le

theorem framed (x : Framed f A u) (r : Bool) : Framed (turn f r) A u := by
  exact ⟨by rw [turn_e]; exact x.axis,by rw [turn_N]; exact x.tilt⟩

theorem build (N U : R3) (n : ‖N‖ = 1) (u : ‖U‖ = 1) (v : inner ℝ U N = 0) :
    ∃ f : Frame R3, f.N = N ∧ f.e = U := by
  obtain ⟨f,y,x,_⟩ := Frame.euclidean.with_axes u n v 0
  exact ⟨rotate f,x,y⟩

end
end Voronoi.Vane
