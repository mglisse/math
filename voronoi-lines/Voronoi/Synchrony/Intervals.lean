import Voronoi.Synchrony.Height

/-!
# Separating the same steps in finitely many ordered coordinates
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

variable [Fintype α] [LinearOrder β] {F : α → α → Prop} {V : Finset α}

structure Windows (F : α → α → Prop) (β : Type) [LinearOrder β] (n : ℕ) where
  lo : Fin n → Edges F → β
  hi : Fin n → Edges F → β
  ok : ∀ i e, lo i e ≤ hi i e
  apart : ∀ ⦃i j⦄, i < j → ∀ ⦃x e f⦄, touches x e → touches x f → hi i e < lo j f

namespace Windows
variable (p : Windows F β m)

def values : Finset β :=
  univ.image fun z : Fin m × Edges F × Bool =>
    if z.2.2 then p.hi z.1 z.2.1 else p.lo z.1 z.2.1

theorem lower (i : Fin m) (e : Edges F) : p.lo i e ∈ p.values :=
  mem_image.mpr ⟨(i,e,false),mem_univ _,rfl⟩

theorem upper (i : Fin m) (e : Edges F) : p.hi i e ∈ p.values :=
  mem_image.mpr ⟨(i,e,true),mem_univ _,rfl⟩

def encode (a : Fintype.card α ≤ 2^h) : Local F m (height m h) where
  lo i e := Timeline.index p.values (p.lo i e)
  hi i e := Timeline.index p.values (p.hi i e)
  ok i e := (Timeline.index_strict _).monotoneOn (p.lower _ _) (p.upper _ _) (p.ok i e)
  size i e := (Timeline.index_lt (p.upper i e)).trans_le
    (card_image_le.trans (card_univ.trans_le (size a)))
  apart _ _ t _ _ _ l r := Timeline.index_strict _ (p.upper _ _) (p.lower _ _) (p.apart t l r)

end Windows

theorem intervals [DecidableEq α] [Fintype ι] (a : Fintype.card α ≤ 2^h) (p : ι → Windows F β (5*b))
    (test : ∀ (T : Edges F → Prop), (∀ u, ∀ ⦃i j : Fin b⦄, i < j → ∀ ⦃e f⦄, T e → T f →
      (p u).hi (slot i 0) e < (p u).lo (slot j 0) f) →
      Sparse V (fun x y => ∃ a : F x y, T ⟨(x,y),a⟩) q D) :
    Sparse V F q (loss (Fintype.card ι) b h * D) := by
  refine together (fun u => (p u).encode a) ?_
  intro T H
  refine test T ?_
  intro u i j t e f l r
  exact ((Timeline.index_strict _).lt_iff_lt ((p u).upper _ _) ((p u).lower _ _)).mp (H u t l r)

end
end Voronoi.Synchrony
