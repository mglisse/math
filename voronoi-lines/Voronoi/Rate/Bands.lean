import Voronoi.Rate.Subdivide

/-!
# Grouping dyadic scales with a variable separation factor
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count Exponent.Budget
open scoped Classical

variable {P Q T : ℕ → Sample R3 → Prop} {b l m : ℕ → ℕ} {u K δ : ℝ} {q : ℕ}

namespace Fits

theorem bands (next : Fits Q) {L : ℕ → ℝ} (κ : Magn L) (pb : Poly b) (pl : Expo l)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → ℝ, (∀ i ∈ S.M, 0 < f i) ∧
      (∀ B : Series S f (b q) (L q), Sparse univ B.record q (l q*levels S.n)) ∧
      ∀ U, ∀ h : U ⊆ S.M, OneBand U f → Represents (Q q) (S.within U h)) :
    Fits P := by
  obtain ⟨J,cost,gap⟩ := κ.majorant
  have grouped : Fits (fun q => Solved.BandTest (Q q) q (b q) (l q) (L q)) := by
    refine next.ordered pb pl ?_
    intro q S h
    obtain ⟨f,pos,apart,cover,leaf⟩ := h
    refine ⟨Dyadic.idx ∘ f,fun w => Series.extract w apart cover,?_⟩
    intro i _
    apply leaf (fiber S.M (Dyadic.idx ∘ f) i) (fun _ z => (mem_fiber.mp z).1)
    refine ⟨2^Dyadic.idx (f i),by positivity,?_⟩
    intro j hj
    obtain ⟨m,e⟩ := mem_fiber.mp hj
    exact Dyadic.band (pos _ m) e
  refine grouped.fixed_partition (cost.add (Poly.const 1)).expo ?_
  intro q S s
  obtain ⟨f,pos,cover,leaf⟩ := plan q S s
  let c := Dyadic.color (J q) ∘ f
  refine ⟨Fin (J q+1),c,(card_le_univ _).trans_eq (Fintype.card_fin _),?_⟩
  intro i _
  apply represents
  let U := fiber S.M c i
  have sub : U ⊆ S.M := fun _ z => (mem_fiber.mp z).1
  refine ⟨f,fun _ hj => pos _ (sub hj),?_,?_,?_⟩
  · intro j hj k hk lt
    exact Dyadic.gap (gap q) (pos _ (sub hj)) (pos _ (sub hk))
      ((mem_fiber.mp hj).2.trans (mem_fiber.mp hk).2.symm) lt
  · intro A
    exact (cover (Series.extend (S:=S) (sub:=sub) A)).mono fun _ _ g =>
      Series.extend_record (S:=S) (sub:=sub) (A:=A) g
  · intro V h w
    exact leaf V (h.trans sub) w

theorem mesh (next : Fits Q) (K : ℝ) (p : 0 < δ)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → R3,
      (∀ i ∈ S.M, ‖f i‖ ≤ K) ∧
      ∀ U, ∀ h : U ⊆ S.M, (∀ i ∈ U, ∀ j ∈ U, ‖f i-f j‖ < δ) →
        Represents (Q q) (S.within U h)) : Fits P := by
  obtain ⟨m,c,t⟩ := Exponent.mesh R3 K p
  refine next.fixed_partition (Expo.const m) ?_
  intro q S s
  obtain ⟨f,bd,step⟩ := plan q S s
  refine ⟨Fin m,c ∘ f,(card_le_univ _).trans_eq (Fintype.card_fin _),?_⟩
  intro i _
  have sub : (S.piece (c ∘ f) i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  apply step _ sub
  intro j hj k hk
  exact t _ _ (bd j (sub hj)) (bd k (sub hk))
    ((mem_fiber.mp hj).2.trans (mem_fiber.mp hk).2.symm)

theorem classify (η : ℕ → ℝ) (next : Fits (fun q S => P q S ∧ Classified (η q) S))
    (sub : ∀ q S, P q S → ∀ U, ∀ h : U ⊆ S.M, P q (S.within U h)) : Fits P := by
  refine next.fixed_partition (Expo.const 16) ?_
  intro q S s
  let f := fun (i : Finset S.label) (r : Fin (S.k+2)) =>
    decide (∃ x ∈ i, S.color x = r ∧ ‖S.Q i x‖ ≤ η q*S.d i)
  refine ⟨_,f,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right S.small 2)).trans
      (by decide)
  intro i _
  have mem : (S.piece f i).M ⊆ S.M := fun _ z => (mem_fiber.mp z).1
  refine represents ⟨sub q _ s _ mem,?_⟩
  intro x
  have eq (j) (hj : j ∈ (S.piece f i).M) : f j (S.color x) = f i (S.color x) :=
    congrFun (mem_fiber.mp hj).2 _
  by_cases z : f i (S.color x) = true
  · left
    intro j hj hx
    obtain ⟨y,hy,e,w⟩ := of_decide_eq_true ((eq j hj).trans z)
    have same : y = x := S.s.inj j (mem hj) hy hx e
    subst y
    exact w
  · right
    intro j hj hx
    exact (lt_of_not_ge (fun e => z ((eq j hj).symm.trans (decide_eq_true ⟨x,hx,rfl,e⟩)))).le

end Fits


end Voronoi.Rate
