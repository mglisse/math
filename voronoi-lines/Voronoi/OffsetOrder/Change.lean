import Voronoi.OffsetOrder.Rows

/-!
# What each single move implies
-/

namespace Voronoi.OffsetOrder

open Finset Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

namespace Tests

variable (s : Tests D S)
include s

theorem six {e₁ e₂ e₃ e₄ e₅ e₆ : β × β} (m₁ : e₁ ∈ S) (m₂ : e₂ ∈ S)
    (m₃ : e₃ ∈ S) (m₄ : e₄ ∈ S) (m₅ : e₅ ∈ S) (m₆ : e₆ ∈ S) :
    ∃ T, Nonempty (Chart D T) ∧ e₁ ∈ T ∧ e₂ ∈ T ∧ e₃ ∈ T ∧ e₄ ∈ T ∧ e₅ ∈ T ∧ e₆ ∈ T := by
  let T := ({e₁,e₂,e₃,e₄,e₅,e₆} : Finset _)
  have sub : T ⊆ S := by simp [T,insert_subset_iff,m₁,m₂,m₃,m₄,m₅,m₆]
  have z : T.card ≤ 6 := by
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    simpa only [card_singleton] using card_insert_le e₅ ({e₆} : Finset _)
  exact ⟨T,s T sub z,by simp [T]⟩

theorem two (m : e ∈ S) (n : f ∈ S) :
    ∃ T, Nonempty (Chart D T) ∧ e ∈ T ∧ f ∈ T := by
  obtain ⟨T,t,u,v,_⟩ := s.six m n m n m n
  exact ⟨T,t,u,v⟩

theorem row (xd : (x,d) ∈ S) (wd : (w,d) ∈ S) (u : D.r x < D.r w) : Smaller D x w := by
  obtain ⟨_,⟨q⟩,p,t⟩ := s.two xd wd
  have ne : x ≠ w := by rintro rfl; exact lt_irrefl _ u
  exact (q.comparable p t ne).resolve_right (fun k => u.not_ge k.2.le)

theorem distinct_row (xb : (x,b) ∈ S) (yb : (y,b) ∈ S) (ne : x ≠ y) : D.r x ≠ D.r y := by
  obtain ⟨_,⟨q⟩,p,t⟩ := s.two xb yb
  exact (q.comparable p t ne).elim (fun k => k.2.ne) (fun k => k.2.ne')

theorem distinct_col (xb : (x,b) ∈ S) (xd : (x,d) ∈ S) (ne : b ≠ d) : D.p b ≠ D.p d := by
  obtain ⟨_,⟨q⟩,p,t⟩ := s.two xb xd
  exact (q.cols p t ne).lt_or_gt.elim (fun k => (q.early p t k).ne')
    (fun k => (q.early t p k).ne)

end Tests

end
end Voronoi.OffsetOrder
