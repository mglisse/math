import Voronoi.TwoScales.Long
import Voronoi.Branches.Count

/-!
# An edge may use any node on its witness path
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {w : Node f → ℕ}
variable {I : Finset (β × β)} {D₀ : ℕ} {g : ℕ → ℕ}
variable [LinearOrder β] {marks : Finset S.label → Finset β}
variable {p q₀ : ↥S.M → Node f}

def Along (S : Sample R3 χ) (F : S.label → S.label → Prop)
    (L₀ : Finset S.label → S.label → S.label → ℝ) (C : ℝ)
    (p q₀ : ↥S.M → Node f) :=
  ∀ i : ↥S.M, ∀ x y, S.Hit i.val x y → F x y →
    ∃ Z : Node f, p i ≤ Z ∧ Z ≤ q₀ i ∧ Entry S i.val x y C (L₀ i.val x y) Z

theorem along (V : Motion χ) (o : Branches.Traversal w) (a : Fin n → I → ↥S.M)
    (hit : ∀ t e, e.val ∈ two (marks (a t e).val))
    (ord : ∀ i j, i < j → ∀ e u, w (q₀ (a i e)) < w (p (a j u)))
    (names : Names S.M π₀ name marks) (pc : 1 ≤ C) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio C R+2) D₀)
    (size : Anchors.amount 0 D₀ (words V m+1) ≤ n) (pn : 0 < n)
    (labels : ∀ e ∈ I, F (π₀ e.1) (π₀ e.2))
    (visits : Along S F L₀ C p q₀)
    (test : Test S π₀ name F L₀ R m (g (levels S.n))) :
    Timeline.Cheap I (cost V m g (levels S.n)) := by
  have pair (t) (e : I) := names.pair _ (a t e).property _ (hit t e)
  have pick (t) (e : I) := visits (a t e) (π₀ e.val.1) (π₀ e.val.2)
    (Sample.hit (S:=S) (mem_occurrences.mpr ⟨(a t e).property,(pair t e).1⟩))
    (labels _ e.property)
  choose A l r data using pick
  exact ordered V o (fun t e => (a t e).val) A data
    (fun i j h e u => (o.mono (r i e)).trans_lt ((ord _ _ h e u).trans_le (o.mono (l j u))))
    pc pr pack size (fun e h => ⟨labels e h,(pair ⟨0,pn⟩ ⟨e,h⟩).2⟩) test

theorem steps (V : Motion χ) (o : Branches.Traversal w) (names : Names S.M π₀ name marks)
    (pc : 1 ≤ C) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio C R+2) D₀)
    (size : Anchors.amount 0 D₀ (words V m+1) ≤ n) (pn : 0 < n)
    {L₁ : Finset S.label → S.label → S.label → ℝ}
    (low : Along S F L₀ C p q₀) (high : Along S (fun x y => ¬F x y) L₁ C p q₀)
    (first : Test S π₀ name F L₀ R m (g (levels S.n)))
    (last : Test S π₀ name (fun x y => ¬F x y) L₁ R m (g (levels S.n))) :
    Branches.Steps (fun i => marks i.val) p q₀ w n (cost V m g (levels S.n)+cost V m g (levels S.n)) := by
  intro E a hit ord
  refine two_parts (fun e => F (π₀ e.1) (π₀ e.2)) ?_ ?_
  · intro I sub h
    let l := fun e : I => (⟨e.val,sub e.property⟩ : ↥E)
    exact along V o (fun i e => a i (l e)) (fun t e => hit t (l e))
      (fun i j u e l' => ord i j u (l e) (l l')) names pc pr pack size pn h low first
  intro I sub h
  let l := fun e : I => (⟨e.val,sub e.property⟩ : ↥E)
  exact along V o (fun i e => a i (l e)) (fun t e => hit t (l e))
    (fun i j u e l' => ord i j u (l e) (l l')) names pc pr pack size pn h high last

end
end Voronoi.TwoScales
