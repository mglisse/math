import Voronoi.Anchors.Order

/-!
# Using another order for the common graph
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

/-- A test in separated ranges of the auxiliary quantity, and a test in
angle order restricted to a single band of that quantity. -/
structure Tests (N : R3) (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (forward : Bool) (R B L K : ℝ) (n b : ℕ) (u v : ℕ → ℕ) : Prop where
  pos : ∀ i ∈ S.M, 0 < a i
  ord : ∀ i ∈ S.M, ∀ j ∈ S.M, L*β S N i < β S N j → Weak forward B (a i) (a j)
  sep : ∀ q, ∀ D : Series S a n R, Sparse univ D.record q (u (levels S.n))
  flat : ∀ q, ∀ U, ∀ h : U ⊆ S.M, OneBand U a →
    ∀ D : Series (S.within U h) (β S N) b K, Sparse univ D.record q (v (levels S.n))

variable {forward : Bool} {u v : ℕ → ℕ}

theorem Tests.sub (t : Tests N S a forward R B L K n b u v) {U} (h : U ⊆ S.M) :
    Tests N (S.within U h) a forward R B L K n b u v := by
  refine ⟨fun _ hi => t.pos _ (h hi),fun _ hi _ hj => t.ord _ (h hi) _ (h hj),?_,?_⟩
  · intro q D
    exact (t.sep q D.extend).mono fun _ _ e => Series.extend_record e
  · intro q W sub f
    exact t.flat q W (sub.trans h) f

theorem Tests.graph (t : Tests N S a forward R B L K n b u v)
    (p : Positive N S) (gap : max B R ≤ 2^k)
    (same : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.color k (a i) = Dyadic.color k (a j))
    (q : ℕ) (A : Series S (β S N) (n*(b+3)) (max L K)) :
    Sparse univ A.record q (u (levels S.n)+v (levels S.n)) := by
  obtain ⟨b₀,r⟩ := max_le_iff.mp gap
  have g (i) (hi : i ∈ S.M) : L*β S N i ≤ max L K * β S N i :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (p i hi).le
  rcases Blocks.selection A.part (index forward ∘ a) A.full
    (fun _ _ lt i hi j hj => index_le b₀ (t.pos i (A.sub _ hi)) (t.pos j (A.sub _ hj))
      (same _ (A.sub _ hi) _ (A.sub _ hj))
      (t.ord _ (A.sub _ hi) _ (A.sub _ hj) ((g _ (A.sub _ hi)).trans_lt (A.gaps lt i hi j hj))))
    with ⟨_,lt⟩|⟨_,inc,_,level⟩
  · obtain ⟨D,s⟩ := sep_indices (forward:=forward) A t.pos same r lt
    exact ((t.sep q D).mono fun _ _ h => s h).grow (Nat.le_add_right _ _)
  · obtain ⟨U,h,e,D,s⟩ := level_indices (forward:=forward) A t.pos (le_max_right L K) p inc level
    exact ((t.flat q U h e D).mono fun _ _ h => s h).grow (Nat.le_add_left _ _)

theorem Pass.ordered {P : R3 → Sample R3 χ → Prop}
    (forward : Bool) (R B L K : ℝ) (n b : ℕ) (su : Slow u) (sv : Slow v)
    (plan : ∀ N S, P N S → ∃ a, Tests N S a forward R B L K n b u v) : Pass P := by
  obtain ⟨k,gap⟩ := pow_unbounded_of_one_lt (max B R) (by norm_num : (1:ℝ) < 2)
  let Q (N : R3) (S : Sample R3 χ) := ∃ a, Tests N S a forward R B L K n b u v ∧
    ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.color k (a i) = Dyadic.color k (a j)
  have f : Pass Q := by
    refine ⟨max L K,n*(b+3),_,su.add sv,?_⟩
    rintro q S N ⟨a,t,s⟩ p
    exact t.graph p gap.le s q
  refine f.partition (Fin (k+1)) ?_
  intro N S w
  obtain ⟨a,t⟩ := plan N S w
  refine ⟨Dyadic.color k ∘ a,?_⟩
  intro i _
  exact ⟨a,t.sub (fun _ h => (mem_fiber.mp h).1),fun _ hj _ hl => (mem_fiber.mp hj).2.trans
    (mem_fiber.mp hl).2.symm⟩

end
end Voronoi.Anchors
