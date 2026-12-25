import Voronoi.Panels.Constant

/-!
# Contact of two cut rules on ordered intervals
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

def Meet (F G : Rule) (M n : ℕ) :=
  ∀ A B f, Rising n f → (∀ i < n, f i ≤ M) → Alternate n A B f →
    Agreed n f (F A) (G B)

theorem basic (M r : ℕ) :
    Meet (Agreement.cuts r M) (Agreement.cuts r M) M (Agreement.length r) :=
  fun _ _ _ a b c => agree a b c

def Contact (v w : View) (a b : ℕ) := ∃ i, a ≤ i ∧ i ≤ b ∧ v.seen i ∧ w.seen i

theorem Contact.mono (h : Contact v w i j) (l : a ≤ i) (u : j ≤ b) : Contact v w a b := by
  obtain ⟨t,x,y,g,z⟩ := h
  exact ⟨t,l.trans x,y.trans u,g,z⟩

theorem Contact.swap (h : Contact v w i j) : Contact w v i j := by
  obtain ⟨t,x,y,g,z⟩ := h
  exact ⟨t,x,y,z,g⟩

def Offers (R : Rows v w a b n) (u : View) (F : Rule) :=
  ∃ S, (∀ t, a ≤ t → t ∈ F S → u.seen t) ∧
    ∀ i < n, ∃ t ∈ S, R.l i ≤ t ∧ t ≤ R.u i

theorem match_rows (e : Meet F G M n) (R : Rows v w a b n) (h : b ≤ M)
    (l : Offers R v F) (s : Offers R w G) : Contact v w a b := by
  obtain ⟨S,ls,hs⟩ := l
  obtain ⟨T,lt,ht⟩ := s
  have prop : ∀ i < n, ∃ t ∈ (if i%2 = 0 then S else T), R.l i ≤ t ∧ t ≤ R.u i := by
    intro i p
    split
    · exact hs _ p
    · exact ht _ p
  choose! f m z using prop
  have r : Rising n f := increasing (fun i p =>
    (z i (by omega)).2.trans_lt ((R.next i p).trans_le (z _ p).1))
  have d : ∀ i < n, f i ≤ b := fun i p => (z i p).2.trans (R.high i p)
  obtain ⟨u,x,y,i,ii,j,jj,g,k⟩ := e S T f r (fun i p => (d i p).trans h) m
  have y0 := ((R.low _ ii).trans (z _ ii).1).trans g
  exact ⟨u,y0,k.trans (d _ jj),ls _ y0 x,lt _ y0 y⟩

end
end Voronoi.Panels
