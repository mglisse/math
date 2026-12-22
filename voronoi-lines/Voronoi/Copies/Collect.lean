import Voronoi.Copies.Price

/-!
# Local budgets for colors of edges
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

omit [Fintype α] [LinearOrder α]

namespace Price

theorem union (a : Price p v F D) (b : Price p v G L) :
    Price p v (fun x y => F x y ∨ G x y) (D+L) := by
  intro E g
  refine ContactOrder.two_parts (fun e => F (p e.1) (p e.2)) ?_ ?_
  · exact fun _ u r => a _ fun e m => ⟨r _ m,(g _ (u m)).2⟩
  exact fun _ u r => b _ fun e m => ⟨(g _ (u m)).1.resolve_left (r _ m),(g _ (u m)).2⟩

theorem collect (A : β → Finset γ) (W : γ → α → α → Prop)
    (bound : ∀ x, (A x).card ≤ m)
    (cover : ∀ x y, F x y → ∃ c ∈ A (v x y), c ∈ A (v y x) ∧ W c x y)
    (test : ∀ c, Price p v (W c) D) : Price p v F (D*(2*m)) := by
  intro E g
  rcases E.eq_empty_or_nonempty with h|⟨e,he⟩
  · intro w; simp [h]
  obtain ⟨c,_⟩ := cover _ _ (g e he).1
  letI : Nonempty γ := ⟨c⟩
  have one (z : β × β) (h : z ∈ E) : ∃ t ∈ A z.1, t ∈ A z.2 ∧ W t (p z.1) (p z.2) := by
    obtain ⟨a,b,d⟩ := g z h
    simpa only [b,d] using cover _ _ a
  choose! f l r t using one
  refine ContactOrder.by_code f ?_ ?_
  · intro a x
    refine le_trans (card_le_card ?_) (bound x)
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨u,rfl⟩ := mem_filter.mp hz
    cases a
    · exact l _ u
    · exact r _ u
  intro H sub ne eq
  obtain ⟨u,m⟩ := ne
  exact test (f u) H fun z h =>
    ⟨(eq z h u m) ▸ t z (sub h),(g _ (sub h)).2⟩

theorem finite [Fintype γ] (W : γ → α → α → Prop) (b : Fintype.card γ ≤ m)
    (cover : ∀ x y, F x y → ∃ c, W c x y)
    (test : ∀ c, Price p v (W c) D) : Price p v F (D*(2*m)) := by
  refine collect (fun _ => univ) W (fun _ => card_univ.le.trans b) ?_ test
  intro x y g
  obtain ⟨c,a⟩ := cover x y g
  exact ⟨c,mem_univ _,mem_univ _,a⟩

theorem steps [Fintype γ] (P : γ → Fin b → α → α → Prop)
    (many : Fintype.card γ*m < b) (cover : ∀ x y, F x y → ∀ i, ∃ c, P c i x y)
    (test : ∀ c, ∀ t : Fin (m+1) ↪o Fin b,
      Price p v (fun x y => F x y ∧ ∀ k, P c (t k) x y) D) :
    Price p v F (D*(2*(Fintype.card γ)^b)) := by
  let T (r : Fin b → γ) := fun x y => F x y ∧ ∀ i, P (r i) i x y
  refine finite T (by simp) ?_ ?_
  · intro x y g
    choose r a using cover x y g
    exact ⟨r,g,a⟩
  intro r
  obtain ⟨c,t,same⟩ := repeated r many
  refine (test c t).mono ?_
  intro x y e
  exact ⟨e.1,fun k => same k ▸ e.2 (t k)⟩

end Price

end
end Voronoi.Copies
