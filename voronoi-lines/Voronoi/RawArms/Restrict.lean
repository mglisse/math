import Voronoi.AffineStars.Split

/-!
# A small set of edges supporting the two arms
-/

namespace Voronoi.RawArms

open Finset Reach Fast Chase WeakOrder
open scoped Classical
noncomputable section

variable {α β γ : Type} {n m k h : ℕ} {S T E F : Finset α}
variable {V : Bool → α → β} {U : Bool → α → γ}
variable {P Q : α → α → Prop} {a τ : Bool} {e f g z : α} {v w : α → β} {o : Sketch β h}

theorem small (l : Arm V E P e a n f) :
    ∃ S ⊆ E, S.card ≤ n+1 ∧ Arm V S P e a n f := by
  induction l with
  | start m => exact ⟨{_},singleton_subset_iff.mpr m,by simp,.start (mem_singleton_self _)⟩
  | @step e f g a n m r b l ih =>
    obtain ⟨S,u,k,t⟩ := ih
    exact ⟨insert e S,insert_subset m u,(card_insert_le ..).trans (Nat.add_le_add_right k _),
      .step (mem_insert_self ..) r b (t.mono (subset_insert ..))⟩

theorem smaller (l : Face V E P n a e f) :
    ∃ S ⊆ E, S.card ≤ 2*n+3 ∧ Face V S P n a e f := by
  obtain ⟨_,_,u,v,rfl⟩ := l
  obtain ⟨S,s,t,x⟩ := small u
  obtain ⟨T,w,r,y⟩ := small v
  exact ⟨S ∪ T,union_subset s w,(card_union_le ..).trans (by omega),
    .of_arms (x.mono subset_union_left) (y.mono subset_union_right)⟩

end
end Voronoi.RawArms
