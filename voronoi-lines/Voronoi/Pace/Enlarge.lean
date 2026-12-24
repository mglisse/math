import Voronoi.Pace.Inspect

/-!
# Testing both the earlier and the later references
-/

namespace Voronoi.Pace

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {N B A : ℕ} {U W : Finset ι}
variable {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {Z : Bool → ℕ → α → α} {L R : Bool → α → α}
variable {Q : ι → Finset α → Prop}
variable {Y : ι → Track α} {G : Palette 4}

def covered (V : Bool → α → β) (D : ι → α → ℕ) (Y : ι → Track α)
    (G : Palette 4) (h M : ℕ) (i : ι) (T : Finset α) :=
  ∃ S, Along V S (earlier (D i)) (Y i) (2*4) M (h+2) ∧
    Supported V S T (rev (earlier (D i))) ∧ Supported V S T (earlier (D i)) ∧
    ∀ e ∈ S, paint 4 M (Y i) e = G

theorem Supported.more (s : Supported V S T P) (l : S ⊆ E) : Supported V E T P := by
  refine ⟨s.1.trans l,?_⟩
  intro e m a
  obtain ⟨f,n,z,x⟩ := s.2 e m a
  exact ⟨f,l n,z,x⟩

theorem enlarge (v : Inspect V E W D Y (6*N) k h M)
    (s : Later V E F W (fun i => rev (earlier (D i))) L)
    (t : Later V E F W (fun i => earlier (D i)) R)
    (d : ∀ e ∈ E, ∀ i ∈ W, paint 4 M (Y i) e = G) :
    Checked F W N k (covered V D Y G h M) := by
  intro T x sz U l p
  let S := expandSet L T ∪ expandSet R T
  have sub : S ⊆ E := union_subset (s.contains x) (t.contains x)
  have size : S.card ≤ 6*N := by
    refine (card_union_le ..).trans ?_
    have y := expanded_size L T
    have z := expanded_size R T
    omega
  obtain ⟨i,m,a⟩ := v _ sub size U l p
  exact ⟨i,m,S,a,Supported.more (s.support x (l m)) subset_union_left,
    Supported.more (t.support x (l m)) subset_union_right,fun _ n => d _ (sub n) _ (l m)⟩

end
end Voronoi.Pace
