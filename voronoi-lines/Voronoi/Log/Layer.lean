import Voronoi.Log.Motion
import Voronoi.Log.Sparsity

/-!
# The two-edge path families and the drawing on any successful test set
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Exponent.Nearest LiftedSlice
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : α → β} {S T : Finset α} {e f : α}

noncomputable def labels (v w : α → β) (S : Finset α) := S.image v ∪ S.image w

theorem labels_le : (labels v w S).card ≤ S.card+S.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem labels_mono (h : S ⊆ T) : labels v w S ⊆ labels v w T :=
  union_subset_union (image_mono _ h) (image_mono _ h)

theorem labels_v (h : e ∈ S) : v e ∈ labels v w S :=
  mem_union_left _ (mem_image_of_mem _ h)

theorem labels_w (h : e ∈ S) : w e ∈ labels v w S :=
  mem_union_right _ (mem_image_of_mem _ h)

structure Layer (v w : α → β) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  G : Gate E
  A : β → Site E
  s : β → Bool
  X : α → E
  L : ℝ
  H : ℝ
  sk : Skew A
  simple : Function.Injective (fun e => (v e,w e))

namespace Layer

variable (a : Layer v w E)

abbrev Moves (a : Layer v w E) (S : Finset α) (e : α) :=
  a.G.Motion a.A (labels v w S) a.s (v e) (w e) (a.X e) a.L a.H

noncomputable def tracks : Tracks α where
  l := a.L
  r := a.H
  paths e f := {r | ∃ d : a.Moves {e,f} e, d.ribbon a.sk = r}
  meet := by
    rintro e f _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨_,p.mem,_,p.meets a.sk,q.meets a.sk⟩
  sep := by
    rintro e f ne _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    have d : ¬ (v e = v f ∧ w e = w f) :=
      fun h => ne (a.simple (Prod.ext h.1 h.2))
    have sub : labels v w {e,f} ⊆ labels v w {f,e} := labels_mono (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
    exact p.separate (q.shrink sub (labels_v (by simp)) (labels_w (by simp))) a.sk d

theorem drawing (S : Finset α) (paths : ∀ e ∈ S, Nonempty (a.Moves S e)) :
    Nonempty (Tracks.Drawing a.tracks S v w) := by
  let d := fun e (he : e ∈ S) => Classical.choice (paths e he)
  let region := fun e => if he : e ∈ S then (d e he).region a.sk else ∅
  have eq (e) (he : e ∈ S) : region e = (d e he).region a.sk := dif_pos he
  refine ⟨a.G.proj ∘ vertex a.A a.s a.H, region, ?_,fun e he => (d e he).signs.1,
    fun e he => (d e he).signs.2,?_,?_⟩
  · intro e he
    rw [eq e he]
    exact (d e he).bridge a.sk
  · intro e he f hf z m n
    rw [eq e he] at m
    rw [eq f hf] at n
    exact (d e he).halves (d f hf) a.sk m n
  · intro e he f hf _ z m axis
    rw [eq e he] at m
    have sub : labels v w {e,f} ⊆ labels v w S :=
      labels_mono (insert_subset he (singleton_subset_iff.mpr hf))
    let r : a.Moves {e,f} e := (d e he).shrink sub (labels_v (by simp)) (labels_w (by simp))
    exact ⟨_,⟨r,rfl⟩,(d e he).crosses a.sk m axis⟩

theorem charge [Fintype α] [Fintype ι] (R : ι → Layer v w E)
    (size : (Fintype.card α)^2 ≤ 2^h) (big : Cut.Overlap.layers k ≤ Fintype.card ι)
    (test : ∀ S : Finset α, S.card ≤ 4 → ∀ U : Finset ι, k < U.card →
      ∃ i ∈ U, ∀ e ∈ S, Nonempty ((R i).Moves S e)) :
    Charged univ v w (Cut.Overlap.cost (Fintype.card ι) h) := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have g : Cut.Good (Tracks.data (fun i => (R i).tracks) size) v w univ k := by
    apply Tracks.good
    intro S _ small U hu
    obtain ⟨i,hi,paths⟩ := test S small U hu
    exact ⟨i,hi,(R i).drawing S paths⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((Nat.succ_pos _).trans_le big)
  refine Cut.Overlap.orient g (fun e f _ _ l r => (R i).simple (Prod.ext l r)) big

end Layer

end Voronoi.Log
