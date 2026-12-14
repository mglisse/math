import Voronoi.Log.Obstructions

/-!
# A prescribed center for each retained close test
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Tight
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Basic

variable {S : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {s : Scale E} {f : Frame E} {O T : E}
variable {K a b d ξ η ε θ : ℝ} {dir : Transverse f T a b}
variable {W : Finset ι} {R : ι → Set ℝ} {C : Finset ℝ} {I : Set ℝ}

theorem fixed (h : Close s O dir S V θ K ξ η ε I)
    (win : Box.Realized (affine s O dir) S V G θ (θ/2) (η*θ/4)) :
    let p := fun i => slope s f O T θ (S i)
    InjOn p (V : Set α) ∧ NoAlternation G V p := by
  let p := fun i => slope s f O T θ (S i)
  have theta : θ ∈ I := h.interval ⟨sub_le_self _ (half_pos h.pt).le,
    le_add_of_nonneg_right (half_pos h.pt).le⟩
  refine ⟨?_,exclude win (half_pos h.pt) (div_pos (mul_pos h.width h.pt)
    (by norm_num)) h.small h.margin ?_ ?_⟩
  · intro i hi j hj eq
    by_contra neq
    exact (h.estimate i hi j hj neq).different theta (zero_le_one.trans h.big)
      h.width.le h.small eq
  · intro i hi j hj lt
    have ne : i ≠ j := fun e => lt.ne (congrArg p e.symm)
    exact (h.estimate _ hi _ hj ne).positive h.pt h.big h.width h.tiny h.small
      le_rfl h.interval lt
  · intro i hi j hj _
    exact ⟨_,_,one_div_pos.mpr (zero_lt_one.trans_le h.big),budget h.big h.pt h.tiny,
      speed dir h.big h.transverse h.pt h.tiny h.unit h.narrow
        (h.aligned _ hi) (h.aligned _ hj) (h.bound _ hi) (h.bound _ hj)⟩

theorem select (h : Trials s O dir S V G K d ξ η ε W R C) (active : Layers.Active G V) 
    (z : ι → ℝ) (centers : ∀ i ∈ W, 0 < z i ∧ Icc (z i-z i/2) (z i+z i/2) ⊆ R i ∧
      2*(ξ+3*(1+K^2)*z i) ≤ 1/(4*K^2)) :
    ∃ i ∈ W, let p := fun j => slope s f O T (z i) (S j)
             InjOn p (V : Set α) ∧ NoAlternation G V p := by
  obtain ⟨w,hw,free,good⟩ := h.choose active
  let θ := z w
  obtain ⟨pt,interval,error⟩ := centers w hw
  have close : Close s O dir S V θ K ξ η ε (R w) :=
    ⟨h.acc.big,h.unit,h.transverse,pt,h.width,h.tiny,h.small,h.margin,error,interval,
      h.aligned,h.bound,good⟩
  refine ⟨w,hw,fixed close ?_⟩
  refine ⟨h.angles,?_⟩
  intro i hi j hj ij
  obtain ⟨g,c,hit⟩ := h.cuts w hw free i hi j hj ij ((h.outer w hw).hit i hi j hj ij)
  exact ⟨g,c.mono interval,fun t ht =>
    (hit t (interval ht)).box dir pt h.width h.narrow ht⟩

end Basic

theorem restrict {ξ : ℝ} {R : ι → Set ℝ} {W U : Finset ι}
    (a : Candidates W R ξ) (sub : U ⊆ W) : Candidates U R ξ :=
  ⟨a.pos,fun _ i _ j => a.disj _ (sub i) _ (sub j),
    fun _ i _ j => a.gap _ (sub i) _ (sub j)⟩

end Tight

open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {K ξ r κ : ℝ} {D : ℕ}
variable {s : Scale E} {O T P U Q R B : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {C : TestGraph S q → Prop}

def defects (q D : ℕ) := D + ((9*q+6)+(9*q+6))^2

theorem size_close (G : TestGraph S q) (D : ℕ) :
    D + (Fintype.card G.I + Fintype.card G.J)^2 ≤ defects q D :=
  Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add G.capL G.capR) 2) _

theorem size_far (G : TestGraph S q) (D : ℕ) :
    D + (Fintype.card G.I ^2 + Fintype.card G.J ^2) ≤ defects q D :=
  le_trans (Nat.add_le_add_left (by nlinarith only [Nat.zero_le (Fintype.card G.I * Fintype.card G.J)]) _) (size_close G D)

namespace Tight

theorem annular (w : Annular s G O T δ A) (fine : A.Fits ξ r)
    (budget : CloseBudget K γ ξ σ m a δ r η ε)
    (dir : Transverse f T u b) (unit : ‖T‖ = 1) (margin : 1/K ≤ u)
    (axis : γ ≤ ‖s.P f.e‖)
    (bound : ∀ i, ‖s.v (G.sites i)‖ ≤ K)
    (aligned : ∀ i, Aligned f.N (s.A (G.sites i) O) K ξ)
    (cuts : AnnularCuts E q D) (d : Display (Has G)) (Y : Finset (Fin n))
    (mid : ∀ i ∈ Y, d.Bracket (slope s f O T (A.lo i) ∘ S.L) (slope s f O T (A.lo i) ∘ S.L)) :
    Y.card ≤ defects q D := by
  by_contra! h
  have target := budget.target.trans (mul_le_mul_of_nonneg_right margin fine.pos.le)
  have size : 1 ≤ K*u := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans_le budget.big)).mp margin
  obtain ⟨C,c,sel⟩ := cuts.close G s f O T ξ A
  have proper := G.proper (s.physical O)
  have center (i : Fin n) (_ : i ∈ Y) : 0 < A.lo i ∧
      Icc (A.lo i-A.lo i/2) (A.lo i+A.lo i/2) ⊆ A.interval i ∧
      2*(ξ+3*(1+K^2)*A.lo i) ≤ 1/(4*K^2) := by
    have le : A.lo i ≤ r := by linarith only [A.lo_pos i,A.valid i,fine.cap i]
    exact ⟨A.lo_pos i,A.center i,by
      linarith only [budget.err,mul_le_mul_of_nonneg_left le (show 0 ≤ 1+K^2 by positivity)]⟩
  have sub : Y ⊆ univ := subset_univ _
  have many : C.card + (univ : Finset (G.I ⊕ G.J)).card^2 < Y.card := by
    rw [card_univ,Fintype.card_sum]
    exact ((Nat.add_le_add_right c _).trans (size_close G D)).trans_lt h
  have trials : Trials s O dir G.sites univ G.links K A.core ξ η ε Y A.interval C :=
    ⟨unit,size,budget.width,budget.tiny,budget.small,budget.axis.trans axis,budget.acc,
      budget.narrow,fun i _ => bound i,fun i _ => aligned i,
      fun i _ j _ => proper.skew i j,fun i _ j _ => proper.angles i j,fun i _ => w.initial i,
      restrict fine.candidates sub,many,fun i hi => ⟨_,center _ hi⟩,
      fun k _ => w.trial fine budget.limit dir target k, fun k hk => sel k (sub hk)⟩
  obtain ⟨i,hi,inj,na⟩ := select trials G.active A.lo center
  exact d.close (slope s f O T (A.lo i)) inj na (mid i hi)

end Tight

namespace Tight

structure CloseTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q D : ℕ) (K γ ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  order : ∀ {S : Sample E} {G : TestGraph S q} {s : Scale E} {O T : E} {κ : ℝ} {n : ℕ} {A : Annuli n κ},
    Annular s G O T ε A → Fine A ε → ∀ {f : Frame E} {u b : ℝ}, Transverse f T u b →
    ‖T‖ = 1 → 1/K ≤ u → γ ≤ ‖s.P f.e‖ → (∀ i, ‖s.v (G.sites i)‖ ≤ K) →
    (∀ i, Aligned f.N (s.A (G.sites i) O) K ε) →
    ∀ d : Display (Has G), ∀ Y : Finset (Fin n),
      (∀ i ∈ Y, d.Bracket (slope s f O T (A.lo i) ∘ S.L)
        (slope s f O T (A.lo i) ∘ S.L)) → Y.card ≤ defects q D

theorem uniform (cuts : AnnularCuts E q D) (big : 1 ≤ K) (pg : 0 < γ) :
    ∃ ε, CloseTest E q D K γ ε := by
  obtain ⟨a,ξ,σ,px,_,_,_,δ,r,η,e,b⟩ := close_uniform 1 big pg
  have pr := b.list.pr (zero_lt_one.trans_le big)
  have pd := b.list.pd
  let ε := min ξ (min δ r)
  have p : 0 < ε := by unfold ε; positivity
  have x : ε ≤ ξ := min_le_left _ _
  have u : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have y : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,x.trans b.list.tiny,?_⟩
  intro S G s O T κ n A w fine f v t dir unit margin axis bound align
  refine annular (w.grow u) (fine.grow p x b.list.tiny y) b dir unit margin axis bound ?_
    cuts
  intro i
  obtain ⟨v,h,close⟩ := align i
  exact ⟨v,h,close.trans x⟩

end Tight

end Voronoi.Log
