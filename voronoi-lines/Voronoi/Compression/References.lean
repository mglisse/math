import Voronoi.Compression.Sample

/-!
# Earlier and later references at each vertex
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

structure Later (V : Bool → α → β) (E F : Finset α) (W : Finset ι)
    (C : ι → α → α → Prop) (R : Bool → α → α) : Prop where
  sub : F ⊆ E
  atEnd : ∀ ⦃e⦄, e ∈ F → ∀ a, R a e ∈ E ∧ V a (R a e) = V a e
  fixed : ∀ ⦃e f a⦄, V a e = V a f → R a e = R a f
  order : ∀ ⦃e⦄, e ∈ F → ∀ a, ∀ i ∈ W, C i e (R a e)

theorem Later.subgraph (r : Later V E F W C R) (s : S ⊆ F) (l : U ⊆ W) :
    Later V E S U C R :=
  ⟨s.trans r.sub,fun _ m => r.atEnd (s m),r.fixed,fun _ m a _ t => r.order (s m) a _ (l t)⟩

def expandSet (R : Bool → α → α) (S : Finset α) :=
  S ∪ S.image (R false) ∪ S.image (R true)

theorem expanded : S ⊆ expandSet R S := Subset.trans subset_union_left subset_union_left

theorem in_expanded (x : e ∈ S) (a : Bool) : R a e ∈ expandSet R S := by
  cases a
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ x))
  · exact mem_union_right _ (mem_image_of_mem _ x)

theorem expanded_size (R : Bool → α → α) (S : Finset α) :
    (expandSet R S).card ≤ 3*S.card := by
  refine (card_union_le ..).trans ?_
  have h := (card_union_le S (S.image (R false))).trans (Nat.add_le_add_left card_image_le _)
  have k := card_image_le (s:=S) (f:=R true)
  omega

theorem Later.contains (r : Later V E F W C R) (s : S ⊆ F) : expandSet R S ⊆ E := by
  have q (a : Bool) : S.image (R a) ⊆ E := by
    intro x m
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    exact (r.atEnd (s h) a).1
  exact union_subset (union_subset (s.trans r.sub) (q false)) (q true)

theorem Later.support (r : Later V E F W C R) (s : S ⊆ F) {i : ι} (l : i ∈ W) :
    Supported V (expandSet R S) S (C i) :=
  ⟨expanded,fun _ m a =>
    ⟨_,in_expanded m a,(r.atEnd (s m) a).2.symm,r.order (s m) a _ l⟩⟩

theorem Later.transfer (r : Later V E F W C R) (z : U ⊆ W)
    (v : Tested V E W (3*N) k C Y h M) {c : Stamp h} (u : Rich V h M c)
    (up : Uphill α h c) (d : ∀ e ∈ E, ∀ i ∈ W, stamp h (Y i) e = c)
    (l : n+4 ≤ h) :
    Tested V F U N k C (fun i => filled h (Y i)) n (smaller h M) := by
  intro S s sz W' t big
  have b := t.trans z
  have sub := r.contains s
  obtain ⟨i,m,a⟩ := v _ sub ((expanded_size ..).trans (Nat.mul_le_mul_left 3 sz)) W' b big
  exact ⟨i,m,compress u up a (fun _ x => d _ (sub x) _ (b m)) (r.support s (b m)) l⟩

end
end Voronoi.Compression
