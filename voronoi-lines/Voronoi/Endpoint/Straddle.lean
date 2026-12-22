import Voronoi.Endpoint.Copies

/-!
# Checking the repetition hypothesis at an intermediate level
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

variable {f : Fork g A → Tag α ι × Tag α ι}

omit [Nonempty ι] [Fintype α] [Fintype ι] in
def Straddles (T : Finset (Fork g A)) (f : Fork g A → Tag α ι × Tag α ι)
    (t : ℕ) (z : Tag α ι × Tag α ι) :=
  ∃ u ∈ T, ∃ v ∈ T, f u = z ∧ f v = z ∧ u.level ≤ t ∧ t < v.level

omit [Fintype α] [Fintype ι] in
theorem Straddles.hit (h : Straddles T f t z) (v : ∀ u ∈ T, u.Sees (f u)) :
    ∃ i ∈ A (labels z), g.track z t i := by
  obtain ⟨u,m,_,_,rfl,_,a,_⟩ := h
  have w := v _ m
  exact ⟨u.key,w.1 ▸ u.chosen,g.tracks w.2 a⟩

theorem limit (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (p : 2 ≤ b) (test : g.Test A (D*2) b C) (see : ∀ u ∈ T, u.Sees (f u))
    (alone : ∀ t z w, Straddles T f t z → Straddles T f t w →
      labels z = labels w → g.square z t = g.square w t → z = w) :
    Limit (T.image f) (appear T f level) b C := by
  intro H _ m
  obtain ⟨x,g1,o⟩ := m
  apply test H
  · rcases H.eq_empty_or_nonempty with h|h
    · simp [Copies,h]
    let i : Fin b := ⟨0,by omega⟩
    let j : Fin b := ⟨1,by omega⟩
    have ij : i < j := Fin.mk_lt_mk.mpr (by decide)
    haveI : Nonempty H := h.to_subtype
    obtain ⟨z,_,u⟩ := exists_max_image univ (x i) univ_nonempty
    have a (v) (mv : v ∈ H) : Straddles T f (x i z) v := by
      let w : H := ⟨v,mv⟩
      obtain ⟨l,c,l1,e⟩ := mem_appear.mp (g1 i w)
      obtain ⟨r,d,r1,y⟩ := mem_appear.mp (g1 j w)
      exact ⟨l,c,r,d,l1,r1,e.trans_le (u w (mem_univ _)),(o i j ij z w).trans_eq y.symm⟩
    exact g.copies k pack cmp (fun v mv => (a v mv).hit see)
      (fun z hz w hw => alone _ _ _ (a z hz) (a w hw))
  · refine ⟨x,?_,o⟩
    intro i e
    obtain ⟨u,m,a,r⟩ := mem_appear.mp (g1 i e)
    rw [← r,← a]
    exact (see _ m).mark

omit [Fintype α] [Fintype ι] in
theorem fixed_square (q : g.Due A P) (h : Straddles T (pair P) t z) (a : Bool) :
    g.tag P (side a z).1 t (ref (side a z)) = side a z := by
  obtain ⟨u,_,v,_,e,d,l,r⟩ := h
  have x := (pair_side P a u).symm.trans (congrArg (side a) e)
  have y := (pair_side P a v).symm.trans (congrArg (side a) d)
  have w := own q u a
  rw [x] at w
  exact g.recover P w (le_antisymm ((g.rank_mono P _ _ r.le).trans_eq (aligned q y))
    ((aligned q x).symm.trans_le (g.rank_mono P _ _ l)))

theorem pair_limit (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C) (T : Finset (Fork g A)) :
    Limit (T.image (pair P)) (appear T (pair P) level) b C := by
  apply limit k pack cmp p test (fun u _ => own_pair q u)
  intro t z w x y l e
  apply side_ext
  intro a
  have c := congrArg (side a) e
  rw [g.square_side,g.square_side] at c
  have d := congrArg (side a) l
  rw [side_label,side_label] at d
  refine (fixed_square q x a).symm.trans (Eq.trans ?_ (fixed_square q y a))
  unfold Grid.spot at c
  rw [d] at c ⊢
  rw [Grid.tag,Grid.tag,g.same_bin P c]

end Fork

end
end Voronoi.Endpoint
