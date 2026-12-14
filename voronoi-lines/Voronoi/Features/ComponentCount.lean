import Voronoi.Features.TieTags

/-!
# Counting connected features from exact sets
-/

namespace Voronoi.Exponent.Nearest

open Set Filter Finset
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}

variable [Fintype α] [Nonempty α] [CompleteSpace E] {m : ℕ}

theorem count_features (g : Generic L) (tag : Finset α → E → Fin m)
    (join : ∀ T : Finset α, T.card ≤ 4 → ∀ x y, x ∈ ties L T →
      tag T x = tag T y → JoinedIn (ties L T) x y) :
    (features L).Finite ∧ (features L).ncard ≤ (active L).card * (16*m) := by
  have pick (c : Finset α × Set E) (h : c ∈ features L) :
      ∃ (p : E) (T : Finset α) (x : E),
        Exact L c.1 p ∧ c.2 = component L c.1 p ∧ Peak L c.1 p T x := by
    obtain ⟨p,hp,e⟩ := h
    obtain ⟨T,x,q⟩ := peak hp
    exact ⟨p,T,x,hp,e,q⟩
  choose! p T x h using pick
  let code (c : Finset α × Set E) := (T c,c.1,tag (T c) (x c))
  have maps : MapsTo code (features L) (tickets (active L) m : Set _) := by
    intro c hc
    obtain ⟨_,_,u⟩ := h c hc
    exact Finset.mem_biUnion.mpr
      ⟨T c,mem_filter.mpr ⟨mem_univ _,x c,u.wins⟩,mem_product.mpr
        ⟨mem_singleton_self _,mem_product.mpr ⟨mem_powerset.mpr u.subset,mem_univ _⟩⟩⟩
  have inj : InjOn code (features L) := by
    intro c hc d hd eq
    obtain ⟨w,e,u⟩ := h c hc
    obtain ⟨_,f,v⟩ := h d hd
    obtain ⟨tt,ss,mm⟩ := (show T c = T d ∧ c.1 = d.1 ∧ tag (T c) (x c) = tag (T d) (x d) by
      simpa only [code,Prod.mk.injEq] using eq)
    rw [← tt,← ss] at v
    rw [← tt] at mm
    have path := join _ (g.bound _ _ u.wins) _ _ u.wins.tied mm
    apply Prod.ext ss
    rw [e,f,← ss]
    exact incident_unique w.nonempty v.wins (g.regular v.wins)
      (u.path w.nonempty g path) v.reached
  refine ⟨Set.Finite.of_injOn maps inj (Finset.finite_toSet _),?_⟩
  refine (Set.ncard_le_ncard_of_injOn code maps inj (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact ticket_bound g

omit [CompleteSpace E] in
theorem active_bound (g : Generic L) : (active L).card ≤
    Fintype.card α ^ 2 + (realized L 1).card + (realized L 2).card := by
  let pairs := (Finset.univ : Finset (α × α)).image fun e => ({e.1,e.2} : Finset α)
  have size : pairs.card ≤ Fintype.card α ^ 2 :=
    Finset.card_image_le.trans_eq (by rw [card_univ,Fintype.card_prod,sq])
  have sub : active L ⊆ pairs ∪ realized L 1 ∪ realized L 2 := by
    intro S hs
    obtain ⟨x,h⟩ := (mem_filter.mp hs).2
    have p := Finset.card_pos.mpr h.nonempty
    have b := g.bound S x h
    rw [Finset.mem_union,Finset.mem_union]
    rcases (show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with a|a|a|a
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp a
      exact .inl (.inl (mem_image.mpr ⟨(i,i),mem_univ _,by simp⟩))
    · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp a
      exact .inl (.inl (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
    · exact .inl (.inr (mem_filter.mpr ⟨mem_univ _,a,x,h⟩))
    · exact .inr (mem_filter.mpr ⟨mem_univ _,a,x,h⟩)
  have left := (Finset.card_union_le pairs (realized L 1)).trans
    (Nat.add_le_add_right size _)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right left _))

end Voronoi.Exponent.Nearest
