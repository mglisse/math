import Voronoi.Branches.Reading

/-!
# Deleting the head whose start is highest in the tree
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

variable {H : α × α → Finset γ} {out : γ → α → Finset α}
variable {R : Finset (γ × Finset α)}

omit [Fintype ι] [Fintype α] in
theorem starts_mono (s : T ⊆ S) :
    startsAt p q H out i T ⊆ startsAt p q H out i S := by
  intro d m
  obtain ⟨l,x,hx,y,hy,r⟩ := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,l,x,s hx,y,s hy,r⟩

omit [Fintype ι] in
theorem recover (τ : Tree γ F) (low : ∀ i, p i ≤ q i) (v : Service g p q H out)
    (z : Supplies g p q H R) (s : S ⊆ g i) (u : 2 ≤ S.card) :
    Readable p q H out i S R := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (startsAt p q H out i S).Nonempty
    · rcases u.eq_or_lt with b|b
      · exact read_pair low b.symm h
      obtain ⟨d,w⟩ := exists_minimal h
      obtain ⟨l,x,hx,y,hy,ne,_,live⟩ := (mem_filter.mp w.1).2
      have count := card_erase_of_mem hy
      obtain ⟨a,T,ma,pt,ct,gen,r,j⟩ :=
        ih _ (erase_ssubset hy) ((erase_subset _ _).trans s) (by omega)
      have after : p i ≤ a ∨ a ∈ startsAt p q H out i S :=
        j.imp_right (fun k => starts_mono (erase_subset _ _) k)
      have bound : d ≤ a := by
        rcases after with k|k
        · exact l.trans k
        exact (τ.chain l (mem_filter.mp k).2.1).elim id (w.2 k)
      refine ⟨a,T,ma,pt,by omega,?_,r,after⟩
      rw [show S.card - T.card = (S.erase y).card - T.card + 1 by omega]
      exact Spans.add_head gen hx hy ne (live _ bound r)
    exact read_points v z s u h

def decode (out : γ → α → Finset α) (n : ℕ) (d : γ × Finset α) :=
  if 2 ≤ d.2.card ∧ d.2.card ≤ n then
    Storage.generate (out d.1) d.2 (n-d.2.card)
  else ∅

omit [Fintype γ] [PartialOrder γ] [Fintype α] in
theorem decode_size (s : ∀ a x, (out a x).card ≤ D) (cap : n ≤ 4) (d : γ × Finset α) :
    (decode out n d).card ≤ (4*(D+1))^2 := by
  unfold decode
  split
  next h =>
    refine (Storage.generate_card (K:=4) (B:=D+1) _ _
      (fun x => (s _ x).trans (Nat.le_succ _)) _ (by omega)).trans ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  next => simp

theorem decoded (τ : Tree γ F) (low : ∀ i, p i ≤ q i) (v : Service g p q H out)
    (s : ∀ a x, (out a x).card ≤ D) (z : Supplies g p q H R)
    (size : ∀ i, (g i).card = n) (pn : 2 ≤ n) (cap : n ≤ 4) :
    (univ.image g).card ≤ (R.card + ∑ e, (H e).card) * (4*(D+1))^2 := by
  have sub : univ.image g ⊆ (book H R).biUnion (decode out n) := by
    intro S m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨d,T,mt,pt,ct,gen,_⟩ := recover τ low v z (i:=i) Subset.rfl (pn.trans_eq (size i).symm)
    rw [size i] at ct gen
    exact mem_biUnion.mpr ⟨(d,T),mt,by
      simp only [decode,pt,ct,and_self,if_true]
      exact gen⟩
  exact (card_le_card sub).trans
    ((Storage.union_card_le _ _ (fun d _ => decode_size s cap d)).trans
      (Nat.mul_le_mul_right _ (book_size H R)))

end
end Voronoi.Branches
