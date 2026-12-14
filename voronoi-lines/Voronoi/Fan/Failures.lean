import Voronoi.Fan.Ranks
import Voronoi.Fan.Batch

/-!
# Many choices of the pivot unless most winners continue together
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

def LargeGroup (L : α → Site R3) (T : Finset α) (x : R3) :=
  ∃ P ⊆ T, 15*T.card < 16*P.card ∧ Continues L P x

def misses (L : α → Site R3) (T : Finset α) (x : R3) (j k : α) : Finset α :=
  T.filter fun i => i ≠ j ∧ i ≠ k ∧ ¬ Survives L {j,k,i} x

theorem misses_sub : misses L T x j k ⊆ T := filter_subset _ _

variable [Fintype α]

theorem Edge.failures (h : Edge L T x j k v) (q : Exact L T x)
    (small : ¬ LargeGroup L T x) (m : 64 ≤ T.card) :
    T.card ≤ 32*(misses L T x j k).card := by
  let A := active L T x j k
  let B := misses L T x j k
  have b : 16*A.card ≤ 15*T.card := by
    by_contra! p
    have ne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,mi⟩ := ne
    obtain ⟨P,r,u,w,_⟩ := h.together q.tied mi
    exact small ⟨P,r,p.trans_le (Nat.mul_le_mul_left 16 (card_le_card u)),w⟩
  have sub : T ⊆ insert j (insert k (A ∪ B)) := by
    intro i hi
    by_cases ij : i = j
    · exact mem_insert.mpr (.inl ij)
    by_cases ik : i = k
    · exact mem_insert_of_mem (mem_insert.mpr (.inl ik))
    refine mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr ?_))
    by_cases e : Survives L {j,k,i} x
    · exact Or.inl (mem_filter.mpr ⟨hi,ij,ik,e⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi,ij,ik,e⟩)
  have size := Finset.card_le_card sub
  have u := Finset.card_insert_le j (insert k (A ∪ B))
  have a := Finset.card_insert_le k (A ∪ B)
  have d := Finset.card_union_le A B
  change T.card ≤ 32*B.card
  omega

def Wins (L : α → Site R3) (a : R3 × α) (ρ : Rank α) :=
  ∃ c : Fin 7, Hit L ρ (drive c) a.1 a.2

def Eligible (L : α → Site R3) (x : R3) (j : α) :=
  64 ≤ mult L x ∧ ¬ LargeGroup L (winners L x) x ∧
    ∃ k v, Edge L (winners L x) x j k v

theorem rate (u : Eligible L x j) :
    (orders α).card ≤ 32 * ((orders α).filter (Wins L (x,j))).card := by
  obtain ⟨m,small,k,v,h⟩ := u
  have q := exact_winners L x
  have p := h.failures q small m
  refine first_rate ⟨j,h.left⟩ misses_sub p _ ?_
  intro i mi ρ l
  obtain ⟨g,ij,ik,e⟩ := mem_filter.mp mi
  have b := h.triple q.tied g ij ik
  obtain ⟨c,_,pos⟩ := drive_pos (b.positive q.tied (triple_sub h.left h.right g) g)
    (by norm_num : (1:ℝ) ≠ 0)
  rw [mul_one] at pos
  exact ⟨c,i,l,q,g,pos,k,v,h,ij,ik,e⟩

variable {A : Finset R3} {E : Finset (R3 × α)}

theorem for_order (pos : 1 ≤ Fintype.card α) (c : GenericCost (Fintype.card α) G)
    (sub : ∀ a ∈ E, a.1 ∈ A) (ρ : Rank α) :
    (E.filter (fun a => Wins L a ρ)).card ≤ 7 * (G * (Fintype.card α)^2 * 4) := by
  have z : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  rw [← z]
  refine pay_flat (P:=fun a u => Hit L ρ (drive u) a.1 a.2) ?_ ?_
  · intro a ha
    obtain ⟨u,g⟩ := (mem_filter.mp ha).2
    exact ⟨u,mem_univ _,g⟩
  intro u _
  exact success_count (ρ:=ρ) (L:=L) (w:=drive u) pos c ρ.injective
    (fun a m => sub a (mem_filter.mp (mem_filter.mp m).1).1) (fun _ m => (mem_filter.mp m).2)

theorem eligible_count (pos : 1 ≤ Fintype.card α) (c : GenericCost (Fintype.card α) G)
    (sub : ∀ a ∈ E, a.1 ∈ A) (h : ∀ a ∈ E, Eligible L a.1 a.2) :
    E.card ≤ 896 * (G * (Fintype.card α)^2) := by
  let R := orders α
  have r : E.card * R.card ≤ 32 * ∑ ρ ∈ R, (E.filter fun a => Wins L a ρ).card := by
    rw [← transpose,Finset.mul_sum]
    simpa only [sum_const,smul_eq_mul] using Finset.sum_le_sum (s:=E)
      (fun a m => rate (h a m))
  have b := sum_flat (A:=R) (mass:=fun ρ => (E.filter fun a => Wins L a ρ).card)
    (fun ρ _ => for_order (L:=L) pos c sub ρ)
  exact Nat.le_of_mul_le_mul_right ((r.trans (Nat.mul_le_mul_left 32 b)).trans_eq (by ring))
    (has_orders α)

def endpoints (L : α → Site R3) (x : R3) := Finset.univ.filter (Eligible L x)

theorem all_endpoints (pos : 1 ≤ Fintype.card α) (c : GenericCost (Fintype.card α) G)
    (L : α → Site R3) (A : Finset R3) :
    ∑ x ∈ A, (endpoints L x).card ≤ 896 * (G * (Fintype.card α)^2) := by
  let P (a : R3 × α) := Eligible L a.1 a.2
  let E := (A ×ˢ Finset.univ).filter P
  have eq : E.card = ∑ x ∈ A, (endpoints L x).card := by
    unfold E endpoints
    have h : ∑ a ∈ A ×ˢ (Finset.univ : Finset α), (if P a then 1 else 0 : ℕ) = E.card := by
      simp only [E,sum_boole,Nat.cast_id]
    rw [← h,Finset.sum_product]
    simp only [P,sum_boole,Nat.cast_id]
  rw [← eq]
  exact eligible_count (E:=E) (A:=A) (L:=L) pos c
    (fun a m => (mem_product.mp (mem_filter.mp m).1).1) (fun _ m => (mem_filter.mp m).2)

end
end Voronoi.Fan
