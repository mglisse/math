import Voronoi.Log.Bridge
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
  L : ℝ
  H : ℝ
  sk : Skew A
  simple : Function.Injective (fun e => (v e,w e))
  allowed : α → α → E → Prop
  link : ∀ e f X Y, allowed e f X → allowed e f Y →
    X ∈ G.inBand A (labels v w {e,f}) s (v e) (w e) L H →
    Y ∈ G.inBand A (labels v w {e,f}) s (v e) (w e) L H →
    JoinedIn (G.inBand A (labels v w {e,f}) s (v e) (w e) L H) X Y

namespace Layer

/-- When an edge has a common witness for every test, the
joining path can be constant. -/
def fixed (G : Gate E) (A : β → Site E) (s : β → Bool) (X : α → E) (L H : ℝ)
    (sk : Skew A) (simple : Function.Injective (fun e => (v e,w e))) : Layer v w E :=
  ⟨G,A,s,L,H,sk,simple,fun e _ p => p = X e,by
    rintro e _ _ _ rfl rfl m _
    exact JoinedIn.refl m⟩

variable (a : Layer v w E)

structure Moves (a : Layer v w E) (S : Finset α) (e : α) where
  X : E
  ok : ∀ f ∈ S, a.allowed e f X
  path : a.G.Motion a.A (labels v w S) a.s (v e) (w e) X a.L a.H

noncomputable def Moves.shrink {a : Layer v w E} (p : a.Moves S e) (sub : T ⊆ S) (m : e ∈ T) :
    a.Moves T e :=
  ⟨p.X,fun _ h => p.ok _ (sub h),p.path.shrink (labels_mono sub) (labels_v m) (labels_w m)⟩

include a in
theorem distinct (ne : e ≠ f) : ¬ (v e = v f ∧ w e = w f) :=
  fun h => ne (a.simple (Prod.ext h.1 h.2))

theorem reverse : ({e,f} : Finset α) ⊆ {f,e} :=
  insert_subset (by simp) (singleton_subset_iff.mpr (by simp))

noncomputable def tracks : Tracks α where
  l := a.L
  r := a.H
  paths e f := {r | ∃ d : a.Moves {e,f} e, d.path.ribbon a.sk = r}
  stable := by
    rintro e f ne _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ ⟨r,rfl⟩
    exact p.path.stable q.path (r.shrink reverse (by simp)).path a.sk (a.distinct ne)
      (a.link e f _ _ (p.ok _ (by simp)) (q.ok _ (by simp))
        ⟨p.path.actual,p.path.mem⟩ ⟨q.path.actual,q.path.mem⟩)
  sep := by
    rintro e f ne _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact p.path.separate (q.shrink reverse (by simp)).path a.sk (a.distinct ne)

theorem drawing (S : Finset α) (paths : ∀ e ∈ S, Nonempty (a.Moves S e)) :
    Nonempty (Tracks.Drawing a.tracks S v w) := by
  let d := fun e (he : e ∈ S) => Classical.choice (paths e he)
  let region := fun e => if he : e ∈ S then (d e he).path.region a.sk else ∅
  have eq (e) (he : e ∈ S) : region e = (d e he).path.region a.sk := dif_pos he
  refine ⟨a.G.proj ∘ vertex a.A a.s a.H, region, ?_,fun e he => (d e he).path.signs.1,
    fun e he => (d e he).path.signs.2,?_,?_⟩
  · intro e he
    rw [eq e he]
    exact (d e he).path.bridge a.sk
  · intro e he f hf z m n
    rw [eq e he] at m
    rw [eq f hf] at n
    exact (d e he).path.halves (d f hf).path a.sk m n
  · intro e he f hf _ z m axis
    rw [eq e he] at m
    have sub : ({e,f} : Finset α) ⊆ S := insert_subset he (singleton_subset_iff.mpr hf)
    let r : a.Moves {e,f} e := (d e he).shrink sub (by simp)
    exact ⟨_,⟨r,rfl⟩,(d e he).path.crosses a.sk m axis⟩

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
