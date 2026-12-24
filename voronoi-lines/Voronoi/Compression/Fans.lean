import Voronoi.Compression.Groups

/-!
# Obtaining the two stars and all their witnesses on successful layers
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

variable {c : Palette H}

theorem plentiful (u : Tournament C) (v : Tested V E W N k C Y (2*H) M)
    (many : k < W.card) (room : 396 ≤ N)
    (d : ∀ e ∈ E, ∀ i ∈ W, paint H M (Y i) e = c)
    (s : Later V E F W (fun i => rev (C i)) L) (t : Later V E F W C R)
    (big : ¬ ThinAt V F 65) : Plentiful V H M c := by
  intro a
  obtain ⟨T,sub,sz,eq⟩ := star_found big a
  let S := expandSet L T ∪ expandSet R T
  have inside : S ⊆ E := union_subset (s.contains sub) (t.contains sub)
  have size : S.card ≤ N := by
    refine (card_union_le ..).trans ?_
    have y := expanded_size L T
    have z := expanded_size R T
    omega
  obtain ⟨i,m,r⟩ := v _ inside size W Subset.rfl many
  refine ⟨S,T,C i,Y i,⟨sz,expanded.trans subset_union_left,eq,?_,?_,?_⟩,r,
    fun _ x => d _ (inside x) i m⟩
  · intro f g _ _ ne
    exact or_iff_not_imp_left.mpr (u.flip _ ne)
  · intro f n
    exact ⟨_,mem_union_left _ (in_expanded n _),(s.atEnd (sub n) (!a)).2,s.order (sub n) _ _ m⟩
  · intro f n
    exact ⟨_,mem_union_right _ (in_expanded n _),(t.atEnd (sub n) (!a)).2.symm,
      t.order (sub n) _ _ m⟩

theorem Tested.suffix (v : Tested V E W N k C Y (2*H) M) :
    Tested V E W N k C (fun i => suffix H (Y i)) H M := by
  intro S s sz U t p
  obtain ⟨i,m,d⟩ := v S s sz U t p
  exact ⟨i,m,d.suffix⟩

theorem Tested.back (v : Tested V E W N k C Y (2*H) M) :
    Tested V E W N k (fun i => rev (C i)) (fun i => back H M (Y i)) H M := by
  intro S s sz U t p
  obtain ⟨i,m,d⟩ := v S s sz U t p
  exact ⟨i,m,d.back⟩

theorem next_stage (u : Tournament C) (v : Tested V E W (3*N) k C Y (2*H) M)
    (many : k < W.card) (room : 396 ≤ 3*N) (more : n+4 ≤ H)
    (d : ∀ e ∈ E, ∀ i ∈ W, paint H M (Y i) e = c)
    (s : Later V E F W (fun i => rev (C i)) L) (t : Later V E F W C R)
    (big : ¬ ThinAt V F 65) :
    ∃ B Z, Tournament B ∧ Tested V F W N k B Z n (smaller H M) := by
  have q := plentiful u v many room d s t big
  rcases half q (by omega) with w|w
  · exact ⟨C,_,u,t.transfer Subset.rfl v.suffix q.last w
      (fun e x i m => congrArg (fun y : Palette H => y.2.1) (d e x i m)) more⟩
  · exact ⟨_,_,tournament_rev u,s.transfer Subset.rfl v.back q.first w
      (fun e x i m => congrArg (fun y : Palette H => y.2.2) (d e x i m)) more⟩

end
end Voronoi.Compression
