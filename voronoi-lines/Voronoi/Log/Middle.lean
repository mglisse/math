import Voronoi.Log.Sparsity

/-!
# Finding the same two middle positions at many layers
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

namespace Middle

variable {E : Finset α} {U W : Finset ι} {e l r a c : α}
variable {v w : α → β} {P Q : ι → α → α → Prop}

structure Fork (E : Finset α) (v : α → β) (e l r : α) : Prop where
  center : e ∈ E
  first : l ∈ E
  last : r ∈ E
  same₁ : v l = v e
  same₂ : v r = v e
  diff₁ : l ≠ e
  diff₂ : e ≠ r
  diff : l ≠ r

def Straddles (P : ι → α → α → Prop) (i : ι) (e l r : α) :=
  P i l e ∧ P i e r

def Possible (P : ι → α → α → Prop) (E : Finset α) (v : α → β)
    (e : α) (W : Finset ι) :=
  ∃ l r, Fork E v e l r ∧ ∃ U ⊆ W, W.card ≤ 6*U.card ∧ ∀ i ∈ U, Straddles P i e l r

open Cut

theorem few (p : Tournament P) (E : Finset α) (v : α → β) (y : β) (W : Finset ι)
    (pos : 0 < W.card) :
    ∃ B : Finset α, B.card ≤ 16 ∧ ∀ e ∈ E, v e = y → e ∈ B ∨ Possible P E v e W := by
  suffices ∃ B : Finset α, B.card ≤ 16 ∧ ∀ e ∈ star E v y, e ∈ B ∨ Possible P E v e W by
    obtain ⟨B,small,rest⟩ := this
    exact ⟨B,small,fun e he ve => rest e (mem_filter.mpr ⟨he,ve⟩)⟩
  apply Cover.defects
  intro S sub hs
  obtain ⟨x,hx,U,su,cu,L,sl,R,sr,cl,cr,lo,hi⟩ := p.split hs (le_refl W.card)
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt cl))
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt cr))
  obtain ⟨ex,vx⟩ := mem_filter.mp (sub hx)
  obtain ⟨el,vl⟩ := mem_filter.mp (sub (sl hl))
  obtain ⟨er,vr⟩ := mem_filter.mp (sub (sr hr))
  obtain ⟨i,ui⟩ := card_pos.mp (show 0 < U.card by omega)
  have f := lo _ hl _ ui
  have g := hi _ hr _ ui
  have diff : l ≠ r :=
    fun d => (p.reverse i _ _ (p.diff _ _ _ f)).mp f (d.symm ▸ g)
  exact ⟨x,hx,l,r,⟨ex,el,er,vl.trans vx.symm,vr.trans vx.symm,p.diff _ _ _ f,p.diff _ _ _ g,diff⟩,
    U,su,cu,fun i ti => ⟨lo _ hl i ti,hi _ hr i ti⟩⟩

def Excludes (P Q : ι → α → α → Prop) (E : Finset α) (v w : α → β) (k : ℕ) :=
  ∀ ⦃e l r a c⦄, Fork E v e l r → Fork E w e a c →
    ∀ U : Finset ι, (∀ i ∈ U, Straddles P i e l r ∧ Straddles Q i e a c) → U.card ≤ k

def cost (b : ℕ) := 2^b * 16
def layers (k : ℕ) := 36*k+1

variable [Fintype ι]

theorem star (p : Tournament P) (E : Finset α) (v : α → β) (y : β) :
    ∃ B : Finset α, B.card ≤ cost (Fintype.card ι) ∧
      ∀ e ∈ E, v e = y → e ∈ B ∨ ∀ W, 0 < W.card → Possible P E v e W := by
  have all (W : Finset ι) : ∃ B : Finset α, B.card ≤ 16 ∧
      ∀ e ∈ E, v e = y → e ∈ B ∨ (0 < W.card → Possible P E v e W) := by
    by_cases h : 0 < W.card
    · obtain ⟨B,s,r⟩ := few p E v y W h
      exact ⟨B,s,fun e he ve => (r e he ve).imp_right fun w _ => w⟩
    · exact ⟨∅,by simp,fun _ _ _ => .inr fun l => (h l).elim⟩
  choose A small test using all
  refine ⟨univ.biUnion A,(Storage.union_card_le _ _ (fun j _ => small j)).trans
    (by simp [cost]),?_⟩
  intro e he ve
  by_cases a : e ∈ univ.biUnion A
  · exact .inl a
  exact .inr fun W => (test W e he ve).resolve_left
    (fun mem => a (mem_biUnion.mpr ⟨W,mem_univ _,mem⟩))

theorem Excludes.charge (t : Excludes P Q E v w k)
    (p : Tournament P) (q : Tournament Q) (big : layers k ≤ Fintype.card ι) :
    Charged E v w (cost (Fintype.card ι)) := by
  choose L ls lc using star p E v
  choose R rs rc using star q E w
  refine ⟨L,R,ls,rs,?_⟩
  intro e he
  rcases lc _ _ he rfl with paid|l
  · exact .inl paid
  rcases rc _ _ he rfl with paid|r
  · exact .inr paid
  unfold layers at big
  obtain ⟨a,b,ab,W,_,wc,left⟩ := l univ (by rw [card_univ]; omega)
  rw [card_univ] at wc
  obtain ⟨c,d,cd,U,sub,uc,right⟩ := r W (by omega)
  have := t ab cd U fun i hi => ⟨left _ (sub hi),right _ hi⟩
  omega

end Middle

end Voronoi.Log
