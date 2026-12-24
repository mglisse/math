import Voronoi.Compression.Record

/-!
# Tests on small edge sets with a bounded number of exceptional layers

All the edges of a test are specified before its successful layer
is chosen. The maximum size of a test can grow at each induction step.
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

def Checked (E : Finset α) (W : Finset ι) (N k : ℕ) (Q : ι → Finset α → Prop) :=
  ∀ S ⊆ E, S.card ≤ N → ∀ U ⊆ W, k < U.card → ∃ j ∈ U, Q j S

theorem Checked.sub {Q : ι → Finset α → Prop} (d : Checked E W N k Q)
    (s : S ⊆ E) (l : U ⊆ W) (m : n ≤ N) : Checked S U n k Q :=
  fun _ x y _ z => d _ (x.trans s) (y.trans m) _ (z.trans l)

def Tested (V : Bool → α → β) (E : Finset α) (W : Finset ι)
    (N k : ℕ) (C : ι → α → α → Prop) (Y : ι → Track α) (h M : ℕ) :=
  Checked E W N k fun i S => Rules V S (C i) (Y i) h M

theorem Tested.sub (d : Tested V E W N k C Y h M) (s : S ⊆ E) (l : U ⊆ W) (m : n ≤ N) :
    Tested V S U n k C Y h M :=
  Checked.sub d s l m

def ThinAt (V : Bool → α → β) (E : Finset α) (n : ℕ) := Thin (V false) (V true) E n

theorem thinAt_iff (a : Bool) : ThinAt V E n ↔ Thin (V a) (V (!a)) E n := by
  cases a
  · exact Iff.rfl
  · exact ⟨Thin.flip,Thin.flip⟩

theorem star_found (bad : ¬ ThinAt V E 65) (a : Bool) :
    ∃ T ⊆ E, T.card = 66 ∧ ∀ ⦃f g⦄, f ∈ T → g ∈ T → V a f = V a g := by
  have large : ∃ y, 66 ≤ (star E (V a) y).card := by
    by_contra! h
    apply bad
    apply (thinAt_iff a).mpr
    exact Thin.of_charged ⟨star E (V a),fun _ => ∅,fun x => Nat.le_of_lt_succ (h x),by simp,
      fun _ m => Or.inl (mem_filter.mpr ⟨m,rfl⟩)⟩
  obtain ⟨y,s⟩ := large
  obtain ⟨T,mT⟩ := powersetCard_nonempty.mpr s
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mT
  exact ⟨T,sub.trans (filter_subset _ _),sz,fun _ _ m n =>
    (mem_filter.mp (sub m)).2.trans (mem_filter.mp (sub n)).2.symm⟩

theorem tournament_rev (t : Tournament C) : Tournament (fun i => rev (C i)) := reverse t

end
end Voronoi.Compression
