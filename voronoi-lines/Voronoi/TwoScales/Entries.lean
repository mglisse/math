import Voronoi.TwoScales.Test

/-!
# Moving the graph from copies to the original sites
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

structure Entry (S : Sample R3 χ) (i : Finset S.label) (x y : S.label)
    (C L : ℝ) (A : Node f) : Prop where
  hit : S.Hit i x y
  chord : ShortPairs.length S i x y ≤ L
  near : ∀ z, z = x ∨ z = y → A.Near C L (S.Q i z)

def graph (π₀ : β → S.label) (I : Finset (β × β)) (x y : S.label) :=
  ∃ e : I, π₀ e.val.1 = x ∧ π₀ e.val.2 = y

omit [Fintype β] in
theorem tables (o : Branches.Traversal w) (a : Fin n → I → Finset S.label)
    (A : Fin n → I → Node f)
    (data : ∀ t e, Entry S (a t e) (π₀ e.val.1) (π₀ e.val.2)
      C (L₀ (a t e) (π₀ e.val.1) (π₀ e.val.2)) (A t e))
    (ord : ∀ i j, i < j → ∀ e u, w (A i e) < w (A j u))
    (pc : 1 ≤ C) (pr : 1 ≤ R) (ne : I.Nonempty)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio C R+2) D₀)
    (size : Anchors.amount 0 D₀ (q+1) ≤ n) :
    ∃ O W₀, ∃ d : Annuli q (ratio C R), Table S O (graph π₀ I) L₀ W₀ C R d := by
  letI : Nonempty ↥I := Finset.nonempty_coe_sort.mpr ne
  obtain ⟨O,d,b,read⟩ := Node.rings o ord (ratio_big pc pr) pack size
  have pick (x y) (m : graph π₀ I x y) :
      ∃ e : I, π₀ e.val.1 = x ∧ π₀ e.val.2 = y := m
  choose! h l r using pick
  let W₀ : Chords.Table S q := fun t x y => a (b t) (h x y)
  refine ⟨O,W₀,d,pc,pr,?_⟩
  intro x y g t
  have u := data (b t) (h x y)
  rw [l _ _ g,r _ _ g] at u
  exact ⟨u.hit,u.chord,fun z m => read t (h x y) (one_pos.trans_le pc).le _ (u.near z m)⟩

theorem ordered (V : Motion χ) (o : Branches.Traversal w) (a : Fin n → I → Finset S.label)
    (A : Fin n → I → Node f)
    (data : ∀ t e, Entry S (a t e) (π₀ e.val.1) (π₀ e.val.2)
      C (L₀ (a t e) (π₀ e.val.1) (π₀ e.val.2)) (A t e))
    (ord : ∀ i j, i < j → ∀ e u, w (A i e) < w (A j u))
    (pc : 1 ≤ C) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio C R+2) D₀)
    (size : Anchors.amount 0 D₀ (words V m+1) ≤ n)
    (labels : ∀ e ∈ I, G (π₀ e.1) (π₀ e.2) ∧ name (π₀ e.1) (π₀ e.2) = e.1 ∧
      name (π₀ e.2) (π₀ e.1) = e.2)
    (test : Test S π₀ name G L₀ R m (g (levels S.n))) :
    Timeline.Cheap I (cost V m g (levels S.n)) := by
  rcases I.eq_empty_or_nonempty with h|h
  · intro p; simp [h]
  obtain ⟨O,W₀,d,p⟩ := tables o a A data ord pc pr h pack size
  have sub : ∀ ⦃x y⦄, graph π₀ I x y → G x y := by
    rintro x y ⟨e,rfl,rfl⟩
    exact (labels _ e.property).1
  exact price V p sub test I fun e m => ⟨⟨⟨e,m⟩,rfl,rfl⟩,(labels _ m).2⟩

end
end Voronoi.TwoScales
