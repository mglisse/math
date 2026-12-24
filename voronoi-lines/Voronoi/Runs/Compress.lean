import Voronoi.Runs.Expand

/-!
# Covering arbitrary simultaneous requests by intervals and purchases
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A B : α × α → Finset ι} {b n D K L : ℕ}

/-- A row buys its pair at one time. It can also be used later if the
head stays on the outgoing list at every time from the start. -/
structure Book (α ι : Type) where
  rows : Finset (ι × α × α)
  out : ι → α → Finset α

def Book.degree (r : Book α ι) (D : ℕ) := ∀ t x, (r.out t x).card ≤ D

def Book.active (r : Book α ι) (t : ι) (e : ι × α × α) : Prop :=
  e.1 ≤ t ∧ ∀ u, e.1 ≤ u → u ≤ t → e.2.2 ∈ r.out u e.2.1

def Book.here (r : Book α ι) (t : ι) :=
  r.rows.filter fun e => e.1 = t ∨ r.active t e

def Matches (e : ι × α × α) (x y : α) : Prop :=
  (e.2.1 = x ∧ e.2.2 = y) ∨ (e.2.1 = y ∧ e.2.2 = x)

def Book.offers (r : Book α ι) (t : ι) (x y : α) : Prop :=
  ∃ e ∈ r.here t, Matches e x y

variable [Fintype ι]
variable (f : Rounding.Flow (expand B) n K)

def compress : Book α ι where
  rows := f.copies.image (fun e => (project e.1,e.2))
  out t x := f.out (toLex (t,⊥)) x ∪ f.out (toLex (t,⊤)) x

theorem space : (compress f).rows.card ≤ 4 * n :=
  card_image_le.trans f.copies_size

theorem degree : (compress f).degree (8 * K) := by
  intro t x
  exact (card_union_le _ _).trans ((Nat.add_le_add (f.out_size _ _) (f.out_size _ _)).trans
    (by omega))

theorem readable {x y : α} {u : Slice α ι} (a : 1 ≤ 2 * f.live x y u) :
    (project (f.first x y u),x,y) ∈ (compress f).here (project u) := by
  let v := f.first x y u
  have slot : v ∈ f.slots x y := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,a⟩)
  have copy : (v,x,y) ∈ f.copies :=
    mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_image_of_mem (fun i => (i,(x,y))) slot⟩
  refine mem_filter.mpr ⟨mem_image_of_mem (fun e : Slice α ι × α × α => (project e.1,e.2)) copy,?_⟩
  have step : project v ≤ project u := Prod.Lex.monotone_fst _ _ (f.first_le _ _ _)
  rcases step.eq_or_lt with h|h
  · exact .inl h
  refine .inr ⟨step,?_⟩
  intro t l r
  rcases l.eq_or_lt with e|e
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,f.warm a
      (Prod.Lex.le_iff.mpr (.inr ⟨e,le_top⟩))
      (Prod.Lex.le_iff.mpr (.inl (e.symm.trans_lt h)))⟩))
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,f.warm a
      (Prod.Lex.le_iff.mpr (.inl e))
      (Prod.Lex.le_iff.mpr (r.eq_or_lt.elim (fun d => .inr ⟨d,bot_le⟩) Or.inl))⟩))

theorem covers {x y : α} {t : ι} (m : t ∈ B (x,y)) : (compress f).offers t x y := by
  have g : 1 ≤ f.live x y (place (x,y) t) + f.live y x (place (x,y) t) :=
    f.enough _ _ _ (mem_image_of_mem _ m)
  by_cases a : 1 ≤ 2 * f.live x y (place (x,y) t)
  · exact ⟨_,readable f a,.inl ⟨rfl,rfl⟩⟩
  · have c : 1 ≤ 2 * f.live y x (place (x,y) t) := by linarith
    exact ⟨_,readable f c,.inr ⟨rfl,rfl⟩⟩

theorem simultaneous (p : Rounding.Budget B n K) (hn : 0 < n) :
    ∃ r : Book α ι, r.rows.card ≤ 16 * n ∧ r.degree (8 * Rounding.scale K) ∧
      ∀ x y t, t ∈ B (x,y) → r.offers t x y := by
  obtain ⟨q⟩ := Rounding.flow (expanded p) (single B) hn
  exact ⟨compress q,(space q).trans (by omega),degree q,fun _ _ _ => covers q⟩

end
end Voronoi.Runs
