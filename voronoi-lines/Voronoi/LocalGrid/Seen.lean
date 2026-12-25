import Voronoi.LocalGrid.Stars

/-!
# Testing multiplicity on a single star
-/

namespace Voronoi.LocalGrid

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork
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
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

omit [Fintype α] in
theorem seen (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (p : 2 ≤ b) (see : ∀ u ∈ T, u.Sees (f u))
    (alone : ∀ t z w, Straddles T f t z → Straddles T f t w →
      labels z = labels w → g.square z t = g.square w t → z = w) :
    Many H (appear T f level) b → Copies H (D*2) := by
  intro m
  obtain ⟨x,g1,o⟩ := m
  rcases H.eq_empty_or_nonempty with h|h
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

end
end Voronoi.LocalGrid
