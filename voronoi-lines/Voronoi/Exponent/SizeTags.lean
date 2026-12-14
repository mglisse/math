import Voronoi.Exponent.AwayPressure

/-!
# Two thresholds suffice for the three projections

Fix η for the angular test and then δ ≤ η for the mixed test.
A pair is either small at level η, large at level δ, or has one
element small at level δ and the other large at level η.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {η δ K L : ℝ} {q b m : ℕ}
variable {x y : S.label} {U : Finset (Finset S.label)}

namespace Series

def take (B : Series S S.d b K) (h : m ≤ b) (w : L ≤ K) :
    Series S S.d m L where
  part t := B.part (Fin.castLE h t)
  sub _ := B.sub _
  full _ := B.full _
  gaps t u e _ hi _ hj :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right w (S.positive_d _ (B.sub _ hi)).le)
      (B.gaps (show Fin.castLE h t < Fin.castLE h u from e) _ hi _ hj)

theorem record.take {B : Series S S.d b K} (r : B.record x y) (h : m ≤ b) (w : L ≤ K) :
    (B.take h w).record x y := fun _ => r _

theorem record.flip {B : Series S S.d b K} (r : B.record x y) : B.record y x := by
  intro t
  obtain ⟨i,hi,z⟩ := r t
  exact ⟨i,hi,z.symm⟩

end Series

def Tiny (S : Sample E χ) (η : ℝ) (x : S.label) :=
  ∀ i ∈ S.M, x ∈ i → ‖S.Q i x‖ ≤ η*S.d i

def Huge (S : Sample E χ) (η : ℝ) (x : S.label) :=
  ∀ i ∈ S.M, x ∈ i → η*S.d i ≤ ‖S.Q i x‖

def Classified (η : ℝ) (S : Sample E χ) := ∀ x, Tiny S η x ∨ Huge S η x

theorem Classified.sub (a : Classified η S) (h : U ⊆ S.M) : Classified η (S.within U h) := by
  intro x
  rcases a x with t | t
  · exact .inl fun _ hi => t _ (h hi)
  · exact .inr fun _ hi => t _ (h hi)

theorem Classified.split (a : Classified η S) (d : Classified δ S) (le : δ ≤ η)
    (x y : S.label) :
    (Tiny S η x ∧ Tiny S η y) ∨ (Huge S δ x ∧ Huge S δ y) ∨
    either (fun x y => Tiny S δ x ∧ Huge S η y) x y := by
  have up {u : S.label} (h : Huge S η u) : Huge S δ u := fun i hi hu =>
    (mul_le_mul_of_nonneg_right le (S.positive_d _ hi).le).trans (h i hi hu)
  by_cases tx : Tiny S η x
  · rcases a y with ty|hy
    · exact .inl ⟨tx,ty⟩
    · rcases d x with sx|hx
      · exact .inr (.inr (.inl ⟨sx,hy⟩))
      · exact .inr (.inl ⟨hx,up hy⟩)
  · have hx := (a x).resolve_left tx
    rcases d y with sy|hy
    · exact .inr (.inr (.inr ⟨sy,hx⟩))
    · exact .inr (.inl ⟨up hx,hy⟩)

theorem Solved.classify {P : Sample E → Prop} (η : ℝ)
    (next : Solved (fun S => P S ∧ Classified η S) q)
    (sub : ∀ S, P S → ∀ U, ∀ h : U ⊆ S.M, P (S.within U h)) : Solved P q := by
  refine next.fixed_partition 16 ?_
  intro S s
  let f := fun (i : Finset S.label) (r : Fin (S.k+2)) =>
    decide (∃ x ∈ i, S.color x = r ∧ ‖S.Q i x‖ ≤ η*S.d i)
  refine ⟨_,f,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right S.small 2)).trans
      (by decide)
  intro i _
  have mem : (S.piece f i).M ⊆ S.M := fun _ z => (mem_fiber.mp z).1
  refine represents ⟨sub _ s _ mem,?_⟩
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

end Voronoi.Exponent.Nearest
