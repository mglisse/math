import Voronoi.Falling.RootRules

/-!
# A common width or a later observation on each edge
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

abbrev spanSteps (m : ℕ) := (m+1)+(m+1)+1
abbrev rootSteps (m : ℕ) := Fintype.card Bool * spanSteps m
def rootFee (m : ℕ) (f : ℕ → ℕ) := fun j => Fintype.card Bool^(rootSteps m+1)*f j

theorem rootFee_slow (m : ℕ) (s : Slow f) : Slow (rootFee m f) := (Slow.const _).mul s

namespace RootTest
variable (b : RootTest S c ε η J a t h w tag axis)
include b

theorem one (d : Scales.Run (χ:=χ) c ε η J n m f)
    (U : Fin (spanSteps m+1) → Finset (Finset S.label))
    (sub : ∀ r, U r ⊆ S.M)
    (gap : ∀ ⦃r r'⦄, r < r' → ∀ i ∈ U r, ∀ j ∈ U r', 2*w i ≤ w j)
    (Z : S.label → S.label → S.label)
    (cover : ∀ x y, F x y → ∀ r, ∃ i ∈ U r, Pinned S w ε s i x y (Z x y)) :
    Sparse univ F q (f (levels S.n)) := by
  let first : Fin (m+1) → Fin (spanSteps m+1) := fun v => ⟨v.val+1,by unfold spanSteps; omega⟩
  let mid : Fin (m+1) → Fin (spanSteps m+1) := fun v => ⟨v.val+m+2,by unfold spanSteps; omega⟩
  let last := Fin.last (spanSteps m)
  have ant ⦃r r'⦄ (e : r < r') (i) (mi : i ∈ U r) (j) (mj : j ∈ U r') : h j ≤ h i := by
    have l := sub _ mi
    have a := sub _ mj
    exact b.order _ l _ a (by linarith only [b.big _ l _ a (gap e i mi j mj), b.below _ l,S.positive_d _ l])
  have pin (x y) (a : F x y) (r) (pr : 0 < r) :
      ∃ i ∈ U r, Pinned S S.d ε s i x y (Z x y) := by
    obtain ⟨i,u,l⟩ := cover x y a r
    obtain ⟨j,v,p⟩ := cover x y a 0
    have g := b.big _ p.hit.mem _ l.hit.mem (gap pr _ v _ u)
    exact ⟨i,u,l.hit,l.first,l.near,l.off,p.small.trans (mul_le_mul_of_nonneg_left
      (by linarith only [g,b.toRoot.size_pos p.hit.mem]) (Scales.fine b.setup).pe.le)⟩
  by_cases drop : ∀ v, ∀ i ∈ U (first v), ∀ j ∈ U last, h j < h i
  · let A := fun i => ∃ v, i ∈ U (first v)
    refine d _ S _ _ tag axis s _ _ _ (b.rules s A) (U ∘ first) ?_ ?_
    · intro r r' e
      exact gap (show first r < first r' by simp [first]; exact e)
    intro x y g v
    obtain ⟨i,u,l⟩ := pin _ _ g (first v) (by simp [Fin.lt_def,first])
    obtain ⟨j,a,p⟩ := pin _ _ g last (by simp [Fin.lt_def,last,spanSteps])
    refine ⟨i,u,_,l,⟨v,u⟩,.inr ⟨j,p,?_⟩⟩
    rintro k ⟨r,w⟩
    exact drop r k w j a
  push Not at drop
  obtain ⟨u,i,a,j,l,e⟩ := drop
  have eq (v) (k) (p : k ∈ U (mid v)) : h k = h i := by
    have x : first u < mid v := by simp [first,mid]; omega
    have y : mid v < last := by simp [Fin.lt_def,mid,last,spanSteps]; omega
    exact le_antisymm (ant x _ a _ p) (e.trans (ant y _ p _ l))
  let A := fun i => ∃ v, i ∈ U (mid v)
  refine d _ S _ _ tag axis s _ _ _ (b.rules s A) (U ∘ mid) ?_ ?_
  · intro r r' e
    exact gap (show mid r < mid r' by simp [mid]; exact e)
  intro x y g v
  obtain ⟨k,p,c⟩ := pin _ _ g (mid v) (by change 0 < v.val+m+2; omega)
  refine ⟨k,p,_,c,⟨v,p⟩,.inl ?_⟩
  rintro k' ⟨r,l⟩
  exact (eq v k p).trans (eq r k' l).symm

end RootTest

end
end Voronoi.Falling
