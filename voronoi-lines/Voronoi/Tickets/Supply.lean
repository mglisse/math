import Voronoi.Tickets.Remain

/-!
# Three independent lists and a test for the marks that still need to be counted
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [PartialOrder τ] {R W : Book α τ} {l t s : τ} {x y z : α} {S : Finset α}
variable {a : Trio ι α} {c : Bool} {q : ι → τ}

/-- A path is served for every mark. For marks satisfying P a direction
through the path is guaranteed, so they cannot survive a deletion. -/
def Supply (I : Finset ι) (e : ι → α × α) (p q : ι → τ)
    (P : ι → Prop) (n D : ℕ) :=
  ∃ R : Book α τ, R.rows.card ≤ n ∧ R.degree D ∧
    ∀ i ∈ I, Access R (p i) (q i) (e i).1 (e i).2 ∧
      (P i → Active R (p i) (q i) (e i).1 (e i).2)

variable {P A B C : ι → Prop} {U : Book α τ}

theorem Supply.mono (h : Supply I e p q P n D) (s : J ⊆ I) (z : ∀ i ∈ J, A i → P i)
    (k : n ≤ m) (l : D ≤ K) : Supply J e p q A m K := by
  obtain ⟨R,t,d,u⟩ := h
  exact ⟨R,t.trans k,fun r x => (d r x).trans l,fun i a =>
    ⟨(u i (s a)).1,fun v => (u i (s a)).2 (z i a v)⟩⟩

def Inc (R W : Book α τ) :=
  R.rows ⊆ W.rows ∧ ∀ t x, R.out t x ⊆ W.out t x

omit [PartialOrder τ] in
theorem Inc.trans (a : Inc R W) (b : Inc W U) : Inc R U :=
  ⟨a.1.trans b.1,fun t x => (a.2 t x).trans (b.2 t x)⟩

theorem Inc.active (a : Inc R W) (h : Active R l t x y) : Active W l t x y := by
  obtain ⟨r,u,v,b,g⟩ := h
  exact ⟨r,a.1 u,v,b,fun s z q => a.2 s _ (g s z q)⟩

theorem Inc.access (a : Inc R W) (h : Access R l t x y) : Access W l t x y := by
  rcases h with ⟨r,u,v,d⟩|r
  · exact .inl ⟨r,a.1 u,v,d⟩
  exact .inr (a.active r)

omit [PartialOrder τ] in
theorem merge (h : R.degree D) (l : U.degree K) :
    ∃ V, Inc R V ∧ Inc U V ∧ V.degree (D+K) ∧ V.rows.card ≤ R.rows.card+U.rows.card :=
  ⟨⟨R.rows ∪ U.rows,fun t x => R.out t x ∪ U.out t x⟩,
    ⟨subset_union_left,fun _ _ => subset_union_left⟩,
    ⟨subset_union_right,fun _ _ => subset_union_right⟩,
    fun t x => (card_union_le _ _).trans (Nat.add_le_add (h t x) (l t x)),card_union_le _ _⟩

variable {n₁ n₂ n₃ D₁ D₂ D₃ : ℕ}

theorem combine (x : Supply I a.short p q A n₁ D₁)
    (y : Supply I (a.long false) p q B n₂ D₂)
    (z : Supply I (a.long true) p q C n₃ D₃) :
    ∃ R : Book α τ, R.rows.card ≤ n₁+n₂+n₃ ∧ R.degree (D₁+D₂+D₃) ∧
      (∀ i ∈ I, All R a i (p i) (q i)) ∧
      ∀ i ∈ I, Hidden R a i (p i) (q i) → ¬ A i ∧ ¬ B i ∧ ¬ C i := by
  obtain ⟨X,r,d,b⟩ := x
  obtain ⟨Y,s,g,c⟩ := y
  obtain ⟨Z,t,h,f⟩ := z
  obtain ⟨T,ux,uy,j,k⟩ := merge d g
  obtain ⟨R,u,v,l,w⟩ := merge j h
  have i₁ := ux.trans u
  have i₂ := uy.trans u
  refine ⟨R,w.trans (Nat.add_le_add (k.trans (Nat.add_le_add r s)) t),l,?_,?_⟩
  · intro i m
    rintro (_|(_|_))
    · exact i₁.access (b _ m).1
    · exact i₂.access (c _ m).1
    exact v.access (f _ m).1
  intro i m miss
  exact ⟨fun p => miss none (i₁.active ((b _ m).2 p)),
    fun p => miss (some false) (i₂.active ((c _ m).2 p)),
    fun p => miss (some true) (v.active ((f _ m).2 p))⟩

/-- All three intervals may be different. The marks left over have a
stored record on each pair. -/
theorem thin (v : a.Valid I) (chain : ∀ i ∈ I, ChainAt (p i)) (le : ∀ i ∈ I, p i ≤ q i)
    (x : Supply I a.short p q A n₁ D₁) (y : Supply I (a.long false) p q B n₂ D₂)
    (z : Supply I (a.long true) p q C n₃ D₃) :
    ∃ J ⊆ I, I.card ≤ (n₁+n₂+n₃) * (3*(D₁+D₂+D₃)) + J.card ∧
      ∀ i ∈ J, ¬ A i ∧ ¬ B i ∧ ¬ C i := by
  obtain ⟨R,c,d,u,f⟩ := combine x y z
  obtain ⟨J,s,b,g⟩ := remain v d chain le u
  exact ⟨J,s,b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ c) _),
    fun i m => f _ (s m) (g i m)⟩

theorem count_at (v : a.Valid I) (chain : ∀ i ∈ I, ChainAt (p i))
    (x : Supply I a.short p p A n₁ D₁) (y : Supply I (a.long false) p p B n₂ D₂)
    (z : Supply I (a.long true) p p C n₃ D₃) (local₀ : a.Local I p L) :
    I.card ≤ (n₁+n₂+n₃) * (3*(D₁+D₂+D₃)+6*L) := by
  obtain ⟨R,c,d,u,_⟩ := combine x y z
  exact (at_times v d chain u local₀).trans (Nat.mul_le_mul_right _ c)

end
end Voronoi.Tickets
