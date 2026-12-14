import Voronoi.Log.Middle

/-!
# A five-edge test using only real statistics of the labels
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
variable {F : α → α → Prop} {p q : α → ℝ}

structure Display (F : α → α → Prop) where
  a : α
  c : α
  h : α
  j : α
  b : α
  d : α
  cb : F c b
  ab : F a b
  hb : F h b
  cj : F c j
  cd : F c d
  ac : a ≠ c
  ch : c ≠ h
  ah : a ≠ h
  jb : j ≠ b
  bd : b ≠ d
  jd : j ≠ d

namespace Display

def Bracket (D : Display F) (p q : α → ℝ) :=
  p D.a ≤ p D.c ∧ p D.c ≤ p D.h ∧ q D.j ≤ q D.b ∧ q D.b ≤ q D.d

def cost (b : ℕ) := Middle.cost b + Middle.cost b

open Middle

private def ahead [LinearOrder β] (p : ι → β → ℝ) (i : ι) (x y : β) :=
  toLex (p i x,x) < toLex (p i y,y)

private theorem wins [LinearOrder β] (p : ι → β → ℝ) : Tournament (ahead p) := by
  refine ⟨fun i x y a => ?_,fun i x y ne => ?_⟩
  · rintro rfl
    exact lt_irrefl _ a
  · have d : toLex (p i x,x) ≠ toLex (p i y,y) :=
      fun g => ne (congrArg Prod.snd (toLex.injective g))
    exact ⟨fun a => not_lt_of_gt a, fun a => lt_of_le_of_ne (le_of_not_gt a) d⟩

private theorem cmp [LinearOrder β] {p : ι → β → ℝ} {i : ι} {x y : β}
    (a : ahead p i x y) : p i x ≤ p i y :=
  (Prod.Lex.lt_iff.mp a).elim (fun h => h.le) fun h => h.1.le

variable [Fintype α] [DecidableEq α] [Fintype ι] {left : α → Prop}
variable {u : ℕ}

theorem sparse (P Q : ι → α → ℝ)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (big : Middle.layers k ≤ Fintype.card ι)
    (test : ∀ D : Display F, ∀ U : Finset ι, (∀ t ∈ U, D.Bracket (P t) (Q t)) → U.card ≤ k) :
    Sparse univ F u (cost (Fintype.card ι)) := by
  let B := {e : α × α // F e.1 e.2}
  let l (e : B) := e.val.1
  let r (e : B) := e.val.2
  letI : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  let pp := fun i => P i ∘ l
  let qq := fun i => Q i ∘ r
  have simple {e f : B} (x : l e = l f) (y : r e = r f) : e = f :=
    Subtype.ext (Prod.ext x y)
  have ex : Excludes (ahead qq) (ahead pp) univ l r k := by
    intro e j d a h x y U mid
    let D : Display F := {
      a := l a, c := l e, h := l h, j := r j, b := r e, d := r d
      cb := e.property
      ab := y.same₁ ▸ (show F (l a) (r a) from a.property)
      hb := y.same₂ ▸ (show F (l h) (r h) from h.property)
      cj := x.same₁ ▸ (show F (l j) (r j) from j.property)
      cd := x.same₂ ▸ (show F (l d) (r d) from d.property)
      ac := fun g => y.diff₁ (simple g y.same₁)
      ch := fun g => y.diff₂ (simple g y.same₂.symm)
      ah := fun g => y.diff (simple g (y.same₁.trans y.same₂.symm))
      jb := fun g => x.diff₁ (simple x.same₁ g)
      bd := fun g => x.diff₂ (simple x.same₂.symm g)
      jd := fun g => x.diff (simple (x.same₁.trans x.same₂.symm) g) }
    apply test D
    intro t ht
    obtain ⟨⟨jb,bd⟩,ac,ch⟩ := mid _ ht
    exact ⟨cmp (p:=pp) ac,cmp (p:=pp) ch,cmp (p:=qq) jb,cmp (p:=qq) bd⟩
  exact (ex.charge (wins qq) (wins pp) big).sparse lr
    (fun x y g => ⟨⟨(x,y),g⟩,mem_univ _,rfl,rfl⟩)

omit [Fintype ι] in
theorem sequence (P Q : Fin b → α → ℝ)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (big : Middle.layers k ≤ b)
    (test : ∀ D : Display F, ∀ t : Fin (k+1) ↪o Fin b,
      (∀ i, D.Bracket (P (t i)) (Q (t i))) → False) :
    Sparse univ F u (cost b) := by
  rw [← Fintype.card_fin b]
  refine sparse P Q lr (by rwa [Fintype.card_fin]) ?_
  intro D U ok
  by_contra! h
  obtain ⟨W,sub,eq⟩ := le_card_iff_exists_subset_card.mp h
  exact test D (W.orderEmbOfFin eq) fun i => ok _ (sub (orderEmbOfFin_mem W eq i))

end Display

end Voronoi.Log
