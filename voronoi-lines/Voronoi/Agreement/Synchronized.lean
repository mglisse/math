import Voronoi.Agreement.Bounds
import Voronoi.Synchrony.Intervals

/-!
# Synchronization in several ordered coordinates at an iterated logarithmic cost
-/

namespace Voronoi.Agreement

open Finset Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

open Exponent Exponent.Count

variable {α β ι : Type} {F : α → α → Prop} {V : Finset α} {D : ℕ}

def kept (r : ℕ) (i : Fin b) : Fin (need r b) :=
  ⟨start r i,(Nat.le_add_right ..).trans_lt (last r i)⟩

def endStep (r : ℕ) (i : Fin b) : Fin (need r b) :=
  ⟨start r i + length r,last r i⟩

def step (r : ℕ) (i : Fin b) (j : ℕ) : Fin (need r b) :=
  if h : start r i + (j+1) < need r b then ⟨_,h⟩ else kept r i

theorem step_val (i : Fin b) (q : j < length r) :
    (step r i j).val = start r i + (j+1) := by
  have := last r i
  rw [step,dif_pos (by omega)]

def localWord (p : Local F (need r b) h) (w : Fin b → ℕ) (g : Edges F) :=
  ∀ i, p.hi (kept r i) g < w i ∧ w i ≤ p.hi (endStep r i) g

theorem localCut (p : Local F (need r b) h) (g : Edges F) (i : Fin b) :
    ∃ k ∈ cuts r (2^h) (p.list g.val.1), k ∈ cuts r (2^h) (p.list g.val.2) ∧
      p.hi (kept r i) g + 1 ≤ k ∧ k ≤ p.hi (endStep r i) g := by
  have u : touches g.val.1 g := .inl rfl
  have v : touches g.val.2 g := .inr rfl
  apply Agreement.between (r:=r) (fun j => p.first (step r i j) g.val.1)
    (fun j => p.first (step r i j) g.val.2) _ _ (p.size _ _).le
  · intro j k l m
    have e : step r i j < step r i k := Fin.mk_lt_mk.mpr (by
      change (step r i j).val < (step r i k).val
      rw [step_val i (l.trans m),step_val i m]
      omega)
    exact max_lt (lt_min (p.across e u u) (p.across e u v))
      (lt_min (p.across e v u) (p.across e v v))
  intro j l
  have f : kept r i < step r i j := by
    change start r i < (step r i j).val
    rw [step_val i l]; omega
  have w : p.hi (step r i j) g ≤ p.hi (endStep r i) g := by
    have a : step r i j ≤ endStep r i := by
      change (step r i j).val ≤ start r i + length r
      rw [step_val i l]; omega
    rcases a.eq_or_lt with q|q
    · rw [q]
    exact (p.apart q u u).le.trans (p.ok _ _)
  exact ⟨p.list_mem _ _,p.list_mem _ _,le_min (p.later f u) (p.later f v),
    (max_le (p.early _ u) (p.early _ v)).trans w⟩

theorem ordered {p : Local F (need r b) h} {w : Fin b → ℕ} {e f : Edges F}
    (a : localWord p w e) (l : localWord p w f) {i j : Fin b} (d : i < j) :
    p.hi (kept r i) e < p.lo (kept r j) f :=
  (a i).1.trans_le ((l i).2.trans (p.apart (i:=endStep r i) (j:=kept r j)
    (following r d) (x:=f.val.1) (.inl rfl) (.inl rfl)).le)

def rate (r b h : ℕ) :=
  (need r b)^(power r*b)*(cost r (2^h))^b

theorem together [DecidableEq α] [Fintype ι] (p : ι → Local F (need r b) h)
    (test : ∀ (T : Edges F → Prop), (∀ a, ∀ ⦃i j : Fin b⦄, i < j → ∀ ⦃e f⦄, T e → T f →
      (p a).hi (kept r i) e < (p a).lo (kept r j) f) →
      Sparse V (fun x y => ∃ a : F x y, T ⟨(x,y),a⟩) q D) :
    Sparse V F q (rate r b h ^ Fintype.card ι * D) := by
  let W (x : α) (a : ι) := Agreement.words r (2^h) b ((p a).list x)
  let valid (w : ι → Fin b → ℕ) (g : Edges F) := ∀ a, localWord (p a) (w a) g
  refine Sparse.collect (fun x => Fintype.piFinset (W x))
    (fun w x y => ∃ g : F x y, valid w ⟨(x,y),g⟩) ?_ ?_ ?_
  · intro x
    rw [Fintype.card_piFinset,← card_univ,← prod_const]
    apply prod_le_prod'
    intro a _
    exact (words_size _ _ _ _).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (card_image_le.trans (by simp)) _))
  · intro x y g
    choose w u v f using fun (a : ι) (i : Fin b) => localCut (p a) ⟨(x,y),g⟩ i
    exact ⟨w,Fintype.mem_piFinset.mpr (fun a => Fintype.mem_piFinset.mpr (u a)),
      Fintype.mem_piFinset.mpr (fun a => Fintype.mem_piFinset.mpr (v a)),g,f⟩
  intro w
  exact test (valid w) (fun a _ _ lt _ _ e f => ordered (e a) (f a) lt)

def fees (k r b h : ℕ) := rate r b (height (need r b) h) ^ k

theorem intervals [Fintype α] [DecidableEq α] [Fintype ι] [LinearOrder β]
    (a : Fintype.card α ≤ 2^h) (p : ι → Windows F β (need r b))
    (test : ∀ (T : Edges F → Prop), (∀ u, ∀ ⦃i j : Fin b⦄, i < j → ∀ ⦃e f⦄, T e → T f →
      (p u).hi (kept r i) e < (p u).lo (kept r j) f) →
      Sparse V (fun x y => ∃ a : F x y, T ⟨(x,y),a⟩) q D) :
    Sparse V F q (fees (Fintype.card ι) r b h * D) := by
  refine together (fun u => (p u).encode a) ?_
  intro T H
  refine test T ?_
  intro u i j t e f l s
  exact ((Timeline.index_strict _).lt_iff_lt ((p u).upper _ _) ((p u).lower _ _)).mp (H u t l s)

end
end Voronoi.Agreement
