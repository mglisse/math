import Voronoi.Listing.Names

/-!
# One extra interval forces all previous observations onto one path
-/

namespace Voronoi.Listing

open Finset Heavy Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ} {f : γ → ℕ}

/-- Keep the last observation of each name in reserve. Every earlier
observation of any name lies on the path from all preceding ones to
their respective reserved observations. -/
theorem order_test (o : Blocks univ f) (g : Test E b D)
    {F : Finset (Name α γ)} (m : Many F (steps E f) (b+1)) :
    Cheap (F.image pair) D := by
  obtain ⟨x,l,z⟩ := m
  choose r u d using fun i a => mem_steps.mp (l i a)
  have lift (e : F.image pair) : ∃ a : F, pair a.val = e.val := by
    obtain ⟨a,h,v⟩ := mem_image.mp e.property
    exact ⟨⟨a,h⟩,v⟩
  choose a link using lift
  let y (i : Fin b) (e : F.image pair) := r i.castSucc (a e)
  have onpath (i j : Fin b) (e c : F.image pair) (p : f (y i e) ≤ f (y j c)) :
      y i e ≤ y j c := by
    refine o.span (u i.castSucc (a e)).2.1 p ?_
    have q := z j.castSucc (Fin.last b) (Fin.castSucc_lt_last j) (a c) (a e)
    rw [← d,← d] at q
    exact q.le.trans (o.down (u _ _).2.1)
  apply g _ y
  · intro i e
    rw [← link e]
    exact (u _ _).1
  · intro i e c
    exact (le_total _ _).imp (onpath i i e c) (onpath i i c e)
  intro i j ij e c
  have q : f (y i e) < f (y j c) := by
    unfold y
    rw [d,d]
    exact z _ _ (Fin.castSucc_lt_castSucc_iff.mpr ij) _ _
  exact lt_of_le_not_ge (onpath _ _ _ _ q.le) (fun u => q.not_ge (o.down u))

omit [Fintype α] in
/-- Between visits on a branch each endpoint has an event.
The events need not be attached to a visit. -/
def Spaced (E : γ → Finset (α × α)) (V : γ → Finset α) :=
  ∀ ⦃v w⦄, v < w → ∀ e ∈ E v, e ∈ E w → ∀ x, x = e.1 ∨ x = e.2 →
    ∃ t, v ≤ t ∧ t ≤ w ∧ x ∈ V t

omit [Fintype α] [Fintype γ] in
theorem spaced_of_ends (k : Ends E V) : Spaced E V := by
  intro v w l e m _ x r
  refine ⟨v,le_rfl,l.le,?_⟩
  rcases r with rfl|rfl
  · exact (k _ _ m).1
  exact (k _ _ m).2

def events (V : γ → Finset α) (f : γ → ℕ) (x : α) :=
  (univ.filter fun v => x ∈ V v).image f

theorem charges (o : Blocks univ f) (τ : Forest γ) (k : Spaced E V) :
    Charged (names E) (steps E f) (events V f ∘ Prod.fst) := by
  intro a _
  have both (x : α) (h : x = (pair a).1 ∨ x = (pair a).2) :
      Separated (steps E f a) (events V f x) := by
    intro i p j q l
    obtain ⟨v,m,rfl⟩ := mem_steps.mp p
    obtain ⟨w,n,rfl⟩ := mem_steps.mp q
    obtain ⟨t,r,s,u⟩ := k (o.reflect τ m.2.1 n.2.1 l) _ m.1 n.1 x h
    exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ t,u⟩),o.down r,o.down s⟩
  exact ⟨both _ (.inl rfl),both _ (.inr rfl)⟩

theorem total (o : Blocks univ f) (V : γ → Finset α) :
    weight (events V f) = ∑ v, (V v).card := by
  unfold weight events
  simp_rw [card_image_of_injective _ o.inj,card_filter]
  rw [sum_comm]
  simp

theorem mass_bound (o : Blocks univ f) (E : γ → Finset (α × α)) :
    ∑ v, (E v).card ≤ mass (names E) (steps E f) := by
  unfold mass steps
  simp_rw [card_image_of_injective _ o.inj,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← card_filter]
  refine le_trans (card_le_card ?_) (card_image_le (f:=pair))
  intro e m
  obtain ⟨a,h,k,r⟩ := assign o m
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,r⟩,k⟩

end
end Voronoi.Listing
