import Voronoi.Anchors.Root

/-!
# Common graphs in separated ranges of the viewing angle
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

/-- All views tested in this order have a positive angle from the reference axis. -/
def Positive (N : R3) (S : Sample R3 χ) := ∀ i ∈ S.M, 0 < β S N i

theorem Positive.sub (p : Positive N S) {U} (h : U ⊆ S.M) :
    Positive N (S.within U h) := fun _ hi => p _ (h hi)

def thin (p : Positive N S) (A : Series S (β S N) b K) (f : Fin m → Fin b)
    (mono : StrictMono f) (small : L ≤ K) : Series S (β S N) m L where
  part t := A.part (f t)
  sub _ := A.sub _
  full _ := A.full _
  gaps _ _ lt i hi _ hj := (mul_le_mul_of_nonneg_right small (p i (A.sub _ hi)).le).trans_lt
    (A.gaps (mono lt) _ hi _ hj)

def Pass (P : R3 → Sample R3 χ → Prop) : Prop :=
  ∃ (K : ℝ) (b : ℕ) (f : ℕ → ℕ), Slow f ∧
    ∀ q S N, P N S → Positive N S →
      ∀ A : Series S (β S N) b K, Sparse univ A.record q (f (levels S.n))

namespace Pass

variable {P Q W : R3 → Sample R3 χ → Prop}

theorem mono (test : Pass Q) (h : ∀ N S, P N S → Q N S) : Pass P := by
  obtain ⟨K,b,_,slow,t⟩ := test
  exact ⟨K,b,_,slow,fun q S N p => t q S N (h N S p)⟩

theorem either (p : Pass P) (r : Pass Q) : Pass (fun N S => P N S ∨ Q N S) := by
  obtain ⟨K,b,_,slow,t⟩ := p
  obtain ⟨R,k,_,small,u⟩ := r
  refine ⟨max K R,b+k,_,slow.add small,?_⟩
  rintro q S N (h|h) pos A
  · have m := Nat.le_add_right b k
    exact ((t q S N h pos (thin pos A (Fin.castLE m) (fun _ _ lt => lt)
      (le_max_left K R))).mono fun _ _ e v => e _).grow (Nat.le_add_right _ _)
  · have m := Nat.le_add_left k b
    exact ((u q S N h pos (thin pos A (Fin.castLE m) (fun _ _ lt => lt)
      (le_max_right K R))).mono fun _ _ e v => e _).grow (Nat.le_add_left _ _)

/-- Partition the marks after seeing the axis. Extract a sublist on which
the chosen witnesses all lie in one part. -/
theorem partition (next : Pass Q) (γ : Type) [Fintype γ]
    (plan : ∀ N S, P N S → ∃ z : Finset S.label → γ, ∀ i ∈ S.M, Q N (S.piece z i)) :
    Pass P := by
  obtain ⟨K,b,f,slow,test⟩ := next
  let l := Fintype.card γ*b+1
  refine ⟨K,l,_,(Slow.const (Fintype.card γ^l)).mul slow,?_⟩
  intro q S N h pos A
  obtain ⟨z,good⟩ := plan N S h
  let step (c : γ) (t : Fin l) (x y : S.label) :=
    ∃ i ∈ A.part t, S.Hit i x y ∧ z i = c
  refine Sparse.steps (l:=f (levels S.n)) step (Nat.lt_succ_self _) ?_ ?_
  · intro x y g t
    obtain ⟨i,hi,w⟩ := g t
    exact ⟨_,i,hi,w,rfl⟩
  intro c u
  let F (x y : S.label) := A.record x y ∧ ∀ t, step c (u t) x y
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨i,hi,e⟩ := show ∃ i ∈ S.M, z i = c by
    obtain ⟨x,y,w⟩ := ne
    obtain ⟨i,_,v,a⟩ := w.2 0
    exact ⟨i,v.mem,a⟩
  let U := fiber S.M z i
  have sub : U ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  obtain ⟨D,r⟩ := keep_series (z:=β S N) (K:=K) sub (A.part ∘ u) ne (by
    intro x y g t
    obtain ⟨j,hj,w,d⟩ := g.2 t
    exact ⟨j,hj,mem_fiber.mpr ⟨w.mem,d.trans e.symm⟩,w⟩)
    (fun _ _ lt _ hj _ _ hk _ => A.gaps (u.strictMono lt) _ hj _ hk)
  exact (test q _ _ (good i hi) (pos.sub sub)
    (thin (pos.sub sub) D Fin.castSucc (fun _ _ a => a) le_rfl)).mono fun _ _ g _ => r g _

end Pass

end
end Voronoi.Anchors
