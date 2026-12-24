import Voronoi.Needle.Transfer

/-!
# Discarding the classes already controlled by the length, direction and width estimates
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
variable {depth₀ : ℕ} {Λ : (ℕ → ℕ) → Prop} [Guard.Tally depth₀ Λ]
open Breadth Paths ShortPairs
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- Binary partition in a form allowing a predicate on the
original marks. -/
theorem cut {Q R U : Sample R3 χ → Prop} (x : Guard.Bound (χ:=χ) R (Agreement.Bound depth₀)) (y : Guard.Bound (χ:=χ) U Λ)
    (law : ∀ S, Q S → ∃ g : Finset S.label → Prop,
      (∀ I, ∀ j : I ⊆ S.M, (∀ i ∈ I, ¬ g i) → R (S.within I j)) ∧
      (∀ I, ∀ j : I ⊆ S.M, (∀ i ∈ I, g i) → U (S.within I j))) : Guard.Bound (χ:=χ) Q Λ := by
  refine (x.join y).fixed 2 ?_
  intro S u
  obtain ⟨g,f,h⟩ := law S u
  let k (i) := decide (g i)
  refine ⟨Bool,k,(card_le_univ _).trans (by decide),?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · right
    apply h _ sub
    intro l m
    exact of_decide_eq_true ((mem_fiber.mp m).2.trans z)
  left
  apply f _ sub
  intro l m t
  exact z ((mem_fiber.mp m).2.symm.trans (decide_eq_true t))

theorem lengths (depth₀ n : ℕ) : Guard.Bound (χ:=χ) (Lengths.Rule n) (Agreement.Bound depth₀) := by
  obtain ⟨f,s,y⟩ := Lengths.count_at depth₀
  exact ⟨_,(Agreement.Bound.const (Lengths.fee n)).mul s,fun S h => y S _ ⟨n,rfl,h⟩⟩

theorem gaps (depth₀ : ℕ) (b : 1 ≤ n) : Guard.Bound (χ:=χ) (Tilted.Rule n) (Agreement.Bound depth₀) := by
  obtain ⟨f,s,y⟩ := Tilted.count_at depth₀
  exact ⟨_,(Agreement.Bound.const (Tilted.fee n)).mul s,fun S h => y S _ ⟨n,b,rfl,h⟩⟩

open Powers

/-- Each of these failures is pointwise. When the mark is a
triple all short chords appearing in them are the same pair. -/
def Short (n : ℕ) (S : Sample R3 χ) (i : Finset S.label) :=
  ∃ x y, S.Hit i x y ∧ ShortAt S i x y ∧
    (2*S.d i/Visits.width S i i)^n*length S i x y < S.d i

def Close (n : ℕ) (S : Sample R3 χ) (i : Finset S.label) :=
  ∃ x y, S.Hit i x y ∧ ShortAt S i x y ∧ ¬ Tilted.Open n S i x y

def Hard (n : ℕ) (K : ℝ) (S : Sample R3 χ) :=
  Three S ∧ ∀ i ∈ S.M, Short n S i ∧ Close n S i ∧ ¬ Soft.Large S K i

theorem Short.sub (u : Short n S i) (j : I ⊆ S.M) (m : i ∈ I) : Short n (S.within I j) i := by
  obtain ⟨x,y,t,p,v⟩ := u
  exact ⟨x,y,⟨m,t.left,t.right,t.ne⟩,p,v⟩

theorem Close.sub (u : Close n S i) (j : I ⊆ S.M) (m : i ∈ I) : Close n (S.within I j) i := by
  obtain ⟨x,y,t,p,v⟩ := u
  exact ⟨x,y,⟨m,t.left,t.right,t.ne⟩,p,v⟩

theorem Hard.sub (u : Hard n K S) (j : I ⊆ S.M) : Hard n K (S.within I j) :=
  ⟨fun _ m => u.1 _ (j m),fun _ m => ⟨(u.2 _ (j m)).1.sub j m,
    (u.2 _ (j m)).2.1.sub j m,(u.2 _ (j m)).2.2⟩⟩

end
end Voronoi.Needle
