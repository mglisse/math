import Voronoi.Arbitrary.Graph

/-!
# Pair and triple label sets via short directed paths
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

namespace Short

variable {H : Finset α} {out : Rep α → Finset (Rep α)}

noncomputable def vertices (H : Finset α) := H ×ˢ (Finset.univ : Finset Bool)

noncomputable def pairs (H : Finset α) (out : Rep α → Finset (Rep α)) :=
  (vertices H).biUnion fun a => (out a).image (fun b => ({a.1,b.1} : Finset α))

noncomputable def triples (H : Finset α) (out : Rep α → Finset (Rep α)) :=
  (vertices H).biUnion fun a => (out a).biUnion fun b =>
    (out b).image (fun c => ({a.1,b.1,c.1} : Finset α))

theorem vertices_size (H : Finset α) : (vertices H).card = 2 * H.card := by
  simp [vertices,mul_comm]

theorem pairs_size (q : ∀ a, (out a).card ≤ d) (H : Finset α) :
    (pairs H out).card ≤ 2*d*H.card := by
  unfold pairs
  refine (Storage.union_card_le _ _ (B:=d) (fun a _ => card_image_le.trans (q a))).trans_eq ?_
  rw [vertices_size]
  ring

theorem triples_size (q : ∀ a, (out a).card ≤ d) (H : Finset α) :
    (triples H out).card ≤ 2*d^2*H.card := by
  unfold triples
  refine (Storage.union_card_le _ _ (B:=d*d) ?_).trans_eq (by rw [vertices_size]; ring)
  intro a _
  exact (Storage.union_card_le _ _ (B:=d) fun b _ => card_image_le.trans (q b)).trans
    (Nat.mul_le_mul_right _ (q a))

theorem pair_in {f : α → Rep α} (e : ∀ i, (f i).1 = i) (sub : T ⊆ H) (n : T.card = 2)
    (adj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f j ∈ out (f i) ∨ f i ∈ out (f j)) :
    T ∈ pairs H out := by
  obtain ⟨i,j,ne,r⟩ := card_eq_two.mp n
  have a : i ∈ T := by rw [r]; simp
  have b : j ∈ T := by rw [r]; simp
  have u (i) (m : i ∈ T) : f i ∈ vertices H :=
    mem_product.mpr ⟨by rw [e]; exact sub m,mem_univ _⟩
  rcases adj _ a _ b ne with h|h
  · exact mem_biUnion.mpr ⟨_,u _ a,mem_image.mpr ⟨_,h,by rw [e,e,r]⟩⟩
  · exact mem_biUnion.mpr ⟨_,u _ b,mem_image.mpr ⟨_,h,by rw [e,e,r]; ext; simp [or_comm]⟩⟩

theorem triple_in {f : α → Rep α} (e : ∀ i, (f i).1 = i) (sub : T ⊆ H) (n : T.card = 3)
    (adj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f j ∈ out (f i) ∨ f i ∈ out (f j)) :
    T ∈ triples H out := by
  have path (i j k : α) (hi : i ∈ T) (a : f j ∈ out (f i)) (b : f k ∈ out (f j))
      (s : ({i,j,k} : Finset α) = T) : T ∈ triples H out :=
    mem_biUnion.mpr ⟨f i,mem_product.mpr ⟨by rw [e]; exact sub hi,mem_univ _⟩,
      mem_biUnion.mpr ⟨_,a,mem_image.mpr ⟨_,b,by rw [e,e,e,s]⟩⟩⟩
  obtain ⟨o⟩ := order_exists n
  have a := adj _ o.left _ o.mid o.ij
  have b := adj _ o.mid _ o.right o.jk
  have c := adj _ o.left _ o.right o.ik
  rcases a with a|a <;> rcases b with b|b
  · exact path _ _ _ o.left a b o.list.symm
  · rcases c with c|c
    · exact path _ _ _ o.left c b (by refine Eq.trans ?_ o.list.symm; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    · exact path _ _ _ o.right c a (by refine Eq.trans ?_ o.list.symm; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  · rcases c with c|c
    · exact path _ _ _ o.mid a c (by refine Eq.trans ?_ o.list.symm; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    · exact path _ _ _ o.mid b c (by refine Eq.trans ?_ o.list.symm; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  · exact path _ _ _ o.right b a (by refine Eq.trans ?_ o.list.symm; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)

end Short

end Voronoi.Arbitrary
