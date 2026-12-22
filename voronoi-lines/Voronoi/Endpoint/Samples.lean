import Voronoi.Endpoint.Access

/-!
# Few possible readings from one interval to a larger one
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {k n C D K t : ℕ}
variable {S : ι → Finset α} {L : ℕ}

namespace Decode

variable (f : Flow B C D φ) (G : Board φ B L)
variable {e f' : Record ι α} {i j r : ι} {x y : α}


def base (e : Record ι α) : ι :=
  if h : (serves f e).Nonempty then h.choose else e.1

theorem held (a : i ∈ serves f e) : base f e ∈ serves f e := by
  have h : (serves f e).Nonempty := ⟨i,a⟩
  rw [base,dif_pos h]
  exact h.choose_spec

def size (e : Record ι α) : ℕ :=
  (serves f e).sup fun i => (serves f e).sup fun j => G.level e.2.1 i j

theorem fits (a : i ∈ serves f e) (b : j ∈ serves f e) :
    G.level e.2.1 i j ≤ size f G e :=
  (le_sup (s := serves f e) (f := G.level e.2.1 i) b).trans
    (le_sup (f := fun u => (serves f e).sup (G.level e.2.1 u)) a)

theorem far (a : i ∈ serves f e) :
    ∃ j ∈ serves f e, size f G e ≤ G.level e.2.1 i j := by
  obtain ⟨j,b,h⟩ := exists_max_image (serves f e) (G.level e.2.1 i) ⟨i,a⟩
  refine ⟨j,b,Finset.sup_le fun u p => Finset.sup_le fun v q => ?_⟩
  exact (G.triangle _ u v i).trans (max_le ((G.symm _ _ _).trans_le (h _ p)) (h _ q))

theorem close (a : i ∈ serves f e) (b : x ∈ ends e) :
    G.Near x (base f e) i (size f G e) := by
  have h := held f a
  have t := G.transfer e.2.1 e.2.2 _ _ (mem_filter.mp h).2.1
    (mem_filter.mp a).2.1 _ (fits f G h a)
  simp only [ends,mem_insert,mem_singleton] at b
  rcases b with rfl|rfl
  · exact t.1
  · exact t.2

def explore (e : Record ι α) : Finset (Record ι α) :=
  (ends e).biUnion fun x =>
    (G.sample x (base f e) (size f G e)).biUnion (look f x)

theorem choices (e : Record ι α) :
    (explore f G e).card ≤ 2*(L*(4*D)) := by
  have t : (ends e).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  refine (Exponent.Storage.union_card_le _ _ ?_).trans (Nat.mul_le_mul_right _ t)
  intro x _
  exact (Exponent.Storage.union_card_le _ _ (fun r _ => look_card f x r)).trans
    (Nat.mul_le_mul_right _ (G.small _ _ _))

theorem read (a : i ∈ serves f e) (b : i ∈ serves f f')
    (s : size f G f' ≤ size f G e) (m : e.2.1 ∈ ends f') :
    e ∈ explore f G f' := by
  obtain ⟨j,v,p⟩ := far f G a
  obtain ⟨r,h,l,u⟩ := G.read _ _ _ _ _ (close f G b m) (s.trans p)
  refine mem_biUnion.mpr ⟨_,m,mem_biUnion.mpr ⟨r,h,?_⟩⟩
  cases le_total (φ e.2.1 i) (φ e.2.1 j) with
  | inl t =>
    rw [min_eq_left t] at l
    rw [max_eq_right t] at u
    exact lookup f a v l u
  | inr t =>
    rw [min_eq_right t] at l
    rw [max_eq_left t] at u
    exact lookup f v a l u

end Decode

end
end Voronoi.Endpoint
