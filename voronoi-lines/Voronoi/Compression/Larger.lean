import Voronoi.Compression.References

/-!
# Simultaneous selection of references on both sides
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {Y : ι → Track α}
variable {N B A : ℕ}

variable [Fintype ι]

/-- Selection uses the order, independently of any real coordinates. -/
def dummy (u : Tournament C) : Data α ι 0 :=
  ⟨C,u,fun _ _ => 0,fun _ => {0},by simp,by simp⟩

theorem references (u : Tournament C)
    (bounds : ∀ F, ∀ U ⊆ W, W.card ≤ (36*36)*U.card →
      ∀ L R, Later V E F U (fun i => rev (C i)) L → Later V E F U C R → ThinAt V F n) :
    ThinAt V E (expand (Fintype.card ι) (expand (Fintype.card ι) n)) := by
  let D := dummy u
  refine gather D (V false) (V true) E W ?_
  intro G sub U uw h A x
  apply Thin.flip
  refine gather D (V true) (V false) G U ?_
  intro F s Z zu d B y
  let J : Bool → β → Four α := fun a => if a then B else A
  have fit (e) (m : e ∈ F) (a : Bool) : Span D (V a) E e (J a (V a e)) Z := by
    cases a
    · exact (x e (s m)).restrict zu
    obtain ⟨l,r⟩ := y _ m
    exact ⟨fun _ h => ⟨sub (l _ h).1,(l _ h).2⟩,r⟩
  let L a e := (J a (V a e)).1.2
  let R a e := (J a (V a e)).2.1
  apply Thin.flip
  refine bounds F Z (zu.trans uw) (by omega) L R
    ⟨s.trans sub,?_,?_,?_⟩ ⟨s.trans sub,?_,?_,?_⟩
  · intro e m a
    exact (fit e m a).outer _ (Four.mem _).2.1
  · intro e f a eq; simp [L,eq]
  · intro e m a i t
    exact ((fit e m a).order _ t).2.1
  · intro e m a
    exact (fit e m a).outer _ (Four.mem _).2.2.1
  · intro e f a eq; simp [R,eq]
  · intro e m a i t
    exact ((fit e m a).order _ t).2.2.1

end
end Voronoi.Compression
