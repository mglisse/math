import Voronoi.Synchrony.Choices

/-!
# Separating the intervals at the ends of each edge
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

abbrev Edges (F : α → α → Prop) := {e : α × α // F e.1 e.2}

def touches {F : α → α → Prop} (x : α) (e : Edges F) := x = e.val.1 ∨ x = e.val.2

structure Local (F : α → α → Prop) (n h : ℕ) where
  lo : Fin n → Edges F → ℕ
  hi : Fin n → Edges F → ℕ
  ok : ∀ i e, lo i e ≤ hi i e
  size : ∀ i e, hi i e < 2^h
  apart : ∀ ⦃i j⦄, i < j → ∀ ⦃x e f⦄, touches x e → touches x f → hi i e < lo j f

variable {F : α → α → Prop} {x : α} {g : Edges F}

namespace Local
variable (p : Local F n h)

/-- The first observation on this step at this label. -/
def first (i : Fin n) (x : α) := sInf {t | ∃ e : Edges F, touches x e ∧ p.lo i e = t}

theorem early (i : Fin n) (v : touches x g) : p.first i x ≤ p.hi i g :=
  le_trans (Nat.sInf_le (show p.lo i g ∈ {t | ∃ e : Edges F, touches x e ∧ p.lo i e = t}
    from ⟨g,v,rfl⟩)) (p.ok i g)

theorem later {i j : Fin n} (a : i < j) (v : touches x g) : p.hi i g < p.first j x := by
  have b : {t | ∃ e : Edges F, touches x e ∧ p.lo j e = t}.Nonempty :=
    ⟨p.lo j g,g,v,rfl⟩
  apply Nat.succ_le_iff.mp
  apply le_csInf b
  rintro _ ⟨e,u,rfl⟩
  exact p.apart a v u

theorem across {i j : Fin n} {y : α} (a : i < j) (v : touches x g) (w : touches y g) :
    p.first i x < p.first j y :=
  (p.early i v).trans_lt (p.later a w)

def list (x : α) := univ.image fun i => p.first i x
def common (x : α) := choices h (p.list x)

theorem list_mem (i : Fin n) (x : α) : p.first i x ∈ p.list x :=
  mem_image_of_mem (fun j => p.first j x) (mem_univ i)

theorem cost (x : α) : (p.common x).card ≤ charge n h :=
  choices_size (card_image_le.trans (by simp)) _

end Local

def slot (i : Fin b) (j : Fin 5) : Fin (5*b) := ⟨5*i.val+j.val,by omega⟩

theorem within {i : Fin b} {j k : Fin 5} (p : j < k) : slot i j < slot i k :=
  Fin.mk_lt_mk.mpr (Nat.add_lt_add_left p _)

theorem between {i j : Fin b} (p : i < j) (k l : Fin 5) : slot i k < slot j l :=
  Fin.mk_lt_mk.mpr (by omega)

theorem Local.block (p : Local F (5*b) h) (g : Edges F) (i : Fin b) :
    ∃ k ∈ p.common g.val.1, k ∈ p.common g.val.2 ∧
      p.hi (slot i 0) g < k ∧ k ≤ p.hi (slot i 4) g := by
  have u : touches g.val.1 g := .inl rfl
  have v : touches g.val.2 g := .inr rfl
  obtain ⟨k,c,d,l,r⟩ := four (p.list_mem (slot i 1) g.val.1)
    (p.list_mem (slot i 3) g.val.1) (p.list_mem (slot i 2) g.val.2)
    (p.list_mem (slot i 4) g.val.2) (p.across (within (by decide)) u v).le
    (p.across (within (by decide)) v u) (p.across (within (by decide)) u v).le
    ((p.early _ v).trans_lt (p.size _ _))
  exact ⟨k,c,d,(p.later (within (by decide)) u).trans l,r.trans (p.early _ v)⟩

end
end Voronoi.Synchrony


