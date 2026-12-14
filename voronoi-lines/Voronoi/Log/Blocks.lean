import Voronoi.Log.Panels
import Voronoi.Exponent.SpanCuts

/-!
# Combining disjoint outer blocks with arbitrarily chosen inner tests
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {G : TestGraph S q} {K ξ r κ : ℝ} {D : ℕ}
variable {s : Scale E} {O T P U Q R B : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {C : TestGraph S q → Prop}

namespace Panel

theorem stack [Fintype ι] [Fintype α] {Z : ι → TestGraph S q → Prop}
    (loss : ∀ G, C G → ∀ U : Finset ι, (∀ i ∈ U, ¬ Z i G) → U.card ≤ m)
    (test : ∀ i, Panel (fun G => C G ∧ Z i G) α k) :
    Panel C (ι × α) (Fintype.card ι*k + m*Fintype.card α) := by
  unfold Panel at test
  choose P Q valid using test
  refine ⟨fun i => P i.1 i.2,fun i => Q i.1 i.2,?_⟩
  intro G h z U mid
  let V (i : ι) := U.filter (fun t => t.1 = i)
  let bad (i : ι) := ¬ Z i G
  have bound (i : ι) (_ : i ∈ Finset.univ) :
      (V i).card ≤ k + (if bad i then 1 else 0)*Fintype.card α := by
    have e : ((V i).image Prod.snd).card = (V i).card := card_image_iff.mpr (by
      intro a ha b hb eq
      exact Prod.ext (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm) eq)
    rw [← e]
    by_cases ok : Z i G
    · refine le_trans (valid i G ⟨h,ok⟩ z _ ?_) (Nat.le_add_right _ _)
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨mem,rfl⟩ := mem_filter.mp ht
      exact mid t mem
    · rw [if_pos (show bad i from ok),one_mul]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
  have f := sum_le_sum bound
  unfold V at f
  rw [sum_card_fiberwise_eq_card_filter U Finset.univ Prod.fst,filter_true_of_mem (by simp),sum_add_distrib,
    sum_const,smul_eq_mul,card_univ,← Finset.sum_mul,sum_boole,Nat.cast_id] at f
  exact f.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (loss G h _ (fun _ hx => (mem_filter.mp hx).2))) _)

def repeats (k : ℕ) := 72*k+1

theorem stack_layers :
    Middle.layers (Fintype.card (Fin (repeats m))*k + m*Fintype.card (Fin (repeats k))) ≤
      Fintype.card (Fin (repeats m) × Fin (repeats k)) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold repeats Middle.layers
  nlinarith only [Nat.zero_le k,Nat.zero_le m]

theorem lost {V : Finset α} {P : α → ℝ → Prop} {L R : ι → ℝ} {Y : Finset ι} {r : ℕ}
    (spans : Spans Y L R r) (cuts : FewCuts V P m)
    (hits : ∀ i ∈ Y, ∀ e ∈ V, ∃ t ∈ Icc (L i) (R i), P e t)
    (U : Finset ι) (sub : U ⊆ Y)
    (bad : ∀ i ∈ U, ¬ ∀ t ∈ Icc (L i) (R i), ∀ e ∈ V, P e t) : U.card ≤ m := by
  by_contra! h
  have small : Spans U L R m :=
    ⟨h,fun i hi j hj => spans.disj _ (sub hi) _ (sub hj)⟩
  obtain ⟨i,hi,ok⟩ := small.common cuts (fun i hi => hits _ (sub hi))
  exact bad i hi ok

theorem blocks {x y : S.label} {F : S.label → S.label → Prop} {i j : Fin (S.k+2)}
    {u : ℕ} (roles : RoleGraph S F i j) (pin : F x y)
    (Z : Fin (repeats m) → TestGraph S q → Prop)
    (loss : ∀ G, C G → ∀ U : Finset (Fin (repeats m)),
      (∀ i ∈ U, ¬ Z i G) → U.card ≤ m)
    (test : ∀ i, Panel (fun G => C G ∧ Z i G) (Fin (repeats k)) k)
    (aux : ∀ G : TestGraph S q, (∀ e, F (G.x e) (G.y e)) → Has G x y → C G) :
    Sparse univ F u (Display.cost (repeats m * repeats k)) := by
  have p := stack loss test
  rw [← Fintype.card_fin (repeats m),← Fintype.card_fin (repeats k),← Fintype.card_prod]
  refine sparse (Z:={(x,y)}) (q:=q) roles stack_layers (by simp)
    (by simpa using pin) (p.mono ?_)
  intro G g
  exact aux G g.1 (g.2 _ (mem_singleton_self _))

end Panel

end Voronoi.Log
