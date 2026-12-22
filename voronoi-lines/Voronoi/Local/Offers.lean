import Voronoi.Local.Contacts

/-!
# The two extremal choices at the rank of the root
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

structure Available (S : Sample R3) (C₀ : Finset S.label → Finset R3)
    (r₀ : Finset S.label → ℕ) (root : Finset S.label → Finset S.label)
    (i j : Finset S.label) : Prop where
  mem : j ∈ S.M
  sub : C₀ i ⊆ C₀ j
  level : r₀ (root i) = r₀ j
  lower : row S i ≤ row S j

theorem Saved.available (v : Saved P S c ε η J δ a t C₀ r₀ I root n) (mi : i ∈ I) :
    Available S C₀ r₀ root i (root i) := by
  refine ⟨v.mem mi,v.cell mi,rfl,?_⟩
  by_cases e : i = root i
  · exact (congrArg (row S) e).le
  have b := v.limit (v.inside mi) (v.mem mi) (v.borrowed mi e)
  linarith only [b,v.toOrdinary.le (v.inside mi),(limits (v.inside mi)).1,pos S i]

def First (S : Sample R3) (t : Finset S.label → ℝ)
    (C₀ : Finset S.label → Finset R3) (r₀ : Finset S.label → ℕ)
    (root o : Finset S.label → Finset S.label) (w p : Finset S.label → ℝ) (i : Finset S.label) :=
  i = root i ∧ w i = 2*row S (o i) ∧ p i = t (root i) ∧
  ∀ j, Available S C₀ r₀ root i j → row S j ≤ row S (o i)

def Other (S : Sample R3) (C₀ : Finset S.label → Finset R3) (r₀ : Finset S.label → ℕ)
    (root o : Finset S.label → Finset S.label) (w p : Finset S.label → ℝ) (i : Finset S.label) :=
  i ≠ root i ∧ w i = row S (o i) ∧ p i = S.d (root i) ∧
  ∀ j, Available S C₀ r₀ root i j → row S (o i) ≤ row S j

structure Offers (P : Angles) (S : Sample R3) (c ε η J δ : ℝ) (a t : Finset S.label → ℝ)
    (C₀ : Finset S.label → Finset R3) (r₀ : Finset S.label → ℕ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ)
    (F₀ : Finset (Finset S.label)) (o : Finset S.label → Finset S.label)
    (w p : Finset S.label → ℝ) : Prop extends Saved P S c ε η J δ a t C₀ r₀ I root n where
  sub : F₀ ⊆ I
  offer : ∀ i ∈ F₀, Available S C₀ r₀ root i (o i)
  kind : (∀ i ∈ F₀, First S t C₀ r₀ root o w p i) ∨ (∀ i ∈ F₀, Other S C₀ r₀ root o w p i)

namespace Saved
variable (v : Saved P S c ε η J δ a t C₀ r₀ I root n)
include v

theorem offer_roots (u : F₀ ⊆ I) (fix : ∀ i ∈ F₀, i = root i) :
    ∃ o w p, Offers P S c ε η J δ a t C₀ r₀ I root n F₀ o w p ∧
      ∀ i ∈ F₀, First S t C₀ r₀ root o w p i := by
  let B i := S.M.filter (Available S C₀ r₀ root i)
  have ne (i) (mi : i ∈ F₀) : (B i).Nonempty :=
    ⟨root i,mem_filter.mpr ⟨v.mem (u mi),v.available (u mi)⟩⟩
  choose! o m h using fun i mi => exists_max_image (B i) (row S) (ne i mi)
  have g : ∀ i ∈ F₀, First S t C₀ r₀ root o (fun j => 2*row S (o j)) (t ∘ root) i :=
    fun i mi => ⟨fix _ mi,rfl,rfl,fun _ e => h _ mi _ (mem_filter.mpr ⟨e.mem,e⟩)⟩
  exact ⟨o,_,_,⟨v,u,fun _ a => (mem_filter.mp (m _ a)).2,.inl g⟩,g⟩

theorem offer_others (u : F₀ ⊆ I) (neq : ∀ i ∈ F₀, i ≠ root i) :
    ∃ o w p, Offers P S c ε η J δ a t C₀ r₀ I root n F₀ o w p ∧
      ∀ i ∈ F₀, Other S C₀ r₀ root o w p i := by
  let B i := S.M.filter (Available S C₀ r₀ root i)
  have ne (i) (mi : i ∈ F₀) : (B i).Nonempty :=
    ⟨root i,mem_filter.mpr ⟨v.mem (u mi),v.available (u mi)⟩⟩
  choose! o m h using fun i mi => exists_min_image (B i) (row S) (ne i mi)
  have g : ∀ i ∈ F₀, Other S C₀ r₀ root o (row S ∘ o) (S.d ∘ root) i :=
    fun i mi => ⟨neq _ mi,rfl,rfl,fun _ e => h _ mi _ (mem_filter.mpr ⟨e.mem,e⟩)⟩
  exact ⟨o,_,_,⟨v,u,fun _ a => (mem_filter.mp (m _ a)).2,.inr g⟩,g⟩

end Saved

end
end Voronoi.Local
