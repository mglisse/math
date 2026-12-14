import Voronoi.Germ.Order
import Voronoi.Germ.Runs

/-!
# Records from disjoint triples of retained singleton feet
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {f : α → ℝ} {D : Finset (Finset α)} {P W : Finset α}

theorem Exposed.mono (h : Exposed L T x i j) (s : S ⊆ T) : Exposed L S x i j := by
  obtain ⟨w,e,f⟩ := h
  exact ⟨w,e,fun l m => f l (s m)⟩

/-- The excluded entries in a test on two of the three colors. -/
def Adjacent (L : α → Site R3) (T U : Finset α) (x : R3) :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ S ⊆ T, (∀ l ∈ S, l ∈ U → l = i ∨ l = j) →
    Exposed L S x i j

theorem Block.adjacent (sub : P ⊆ T) (ord : OrderOn L P x k f)
    (h : Block (V ∩ P.erase k) (repeats L T x) f U) :
    Adjacent L (V ∩ P) U x := by
  obtain ⟨_,s,d,g⟩ := h
  have good (i) (mi : i ∈ U) : i ∈ singles L T x := by
    have m := sub (mem_erase.mp (mem_inter.mp (s mi)).2).2
    exact by_contra fun a => Finset.disjoint_left.mp d mi (mem_sdiff.mpr ⟨m,a⟩)
  have inside (i) (mi : i ∈ U) : i ∈ P.erase k := (mem_inter.mp (s mi)).2
  intro i mi j mj _ S r no
  refine ord.edge i (inside i mi) j (inside j mj) S (r.trans inter_subset_right) ?_
  intro l ml lk li lj
  obtain ⟨mv,mp⟩ := mem_inter.mp (r ml)
  have e := mem_erase.mpr ⟨lk,mp⟩
  have ne (a) (ma : a ∈ U) (lne : l ≠ a) : f a ≠ f l :=
    fun z => (mem_filter.mp (good a ma)).2 l (sub mp) lne.symm (ord.equal _ (inside _ ma) _ e z)
  have o : l ∉ U := fun b => (no l ml b).elim li lj
  rcases g l (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mv,e⟩,o⟩) with a|a
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((a i mi).lt_of_ne (ne i mi li).symm))
      (sub_neg.mpr ((a j mj).lt_of_ne (ne j mj lj).symm))
  · exact mul_pos (sub_pos.mpr ((a i mi).lt_of_ne (ne i mi li)))
      (sub_pos.mpr ((a j mj).lt_of_ne (ne j mj lj)))

variable [Fintype α]

/-- The only extra line retained from the winners plays the fourth role. -/
structure Record (L : α → Site R3) (V : Finset α) (x : R3) (W : Finset α) : Prop where
  data : ∃ P i U, Group L (winners L x) P x ∧ i ∈ winners L x \ P ∧
    V ∩ (winners L x \ P) = {i} ∧ W = insert i U ∧ U.card = 3 ∧
    U ⊆ V ∩ P ∧ U ⊆ singles L (winners L x) x ∧ Adjacent L (V ∩ P) U x

omit [Fintype α] in
def OnePerPair (D : Finset (Finset α)) :=
  ∀ U ∈ D, ∀ W ∈ D, ∀ i ∈ U, ∀ j ∈ U, i ≠ j → i ∈ W → j ∈ W → U = W

structure ListAt (L : α → Site R3) (V : Finset α) (x : R3)
    (D : Finset (Finset α)) : Prop where
  data : ∀ W ∈ D, Record L V x W
  sparse : OnePerPair D

theorem list_exists (h : Group L (winners L x) P x) (ord : OrderOn L P x k f)
    (sel : V ∩ (winners L x \ P) = {i}) :
    ∃ D, ListAt L V x D ∧ (V ∩ P.erase k).card ≤
      3*D.card + 3*(V ∩ (P ∩ repeated L x)).card + 2 := by
  let T := V ∩ P.erase k
  let S := repeated L x
  have mi : i ∈ winners L x \ P :=
    (mem_inter.mp (show i ∈ V ∩ (winners L x \ P) by rw [sel]; simp)).2
  have out := (mem_sdiff.mp mi).2
  obtain ⟨B,r⟩ := runs T S f
  let g (U : Finset α) := insert i U
  have safe (U) (m : U ∈ B) : U ⊆ V ∩ P :=
    (r.blocks U m).2.1.trans (Finset.inter_subset_inter (Finset.Subset.refl _) (erase_subset _ _))
  have miss (U) (m : U ∈ B) : i ∉ U := fun v => out (mem_inter.mp (safe U m v)).2
  have eq : (B.image g).card = B.card := by
    apply Finset.card_image_of_injOn
    intro U u W w z
    have e := congrArg (fun A : Finset α => A.erase i) z
    simpa [g,miss U u,miss W w] using e
  refine ⟨B.image g,⟨?_,?_⟩,?_⟩
  · intro W mw
    obtain ⟨U,m,rfl⟩ := mem_image.mp mw
    have b := r.blocks U m
    refine ⟨P,i,U,h,mi,sel,rfl,b.1,safe U m,?_,b.adjacent h.sub ord⟩
    intro j mj
    have a := h.sub (mem_inter.mp (safe U m mj)).2
    exact by_contra fun l => Finset.disjoint_left.mp b.2.2.1 mj (mem_sdiff.mpr ⟨a,l⟩)
  · intro U u W w a au b bu ab aw bw
    obtain ⟨X,p,rfl⟩ := mem_image.mp u
    obtain ⟨Y,q,rfl⟩ := mem_image.mp w
    apply congrArg g
    by_cases f : a = i
    · have l : b ≠ i := fun e => ab (f.trans e.symm)
      exact r.apart X p Y q b ((mem_insert.mp bu).resolve_left l) ((mem_insert.mp bw).resolve_left l)
    · exact r.apart X p Y q a ((mem_insert.mp au).resolve_left f) ((mem_insert.mp aw).resolve_left f)
  · rw [eq]
    have b : (T ∩ S).card ≤ (V ∩ (P ∩ S)).card := by
      refine Finset.card_le_card ?_
      intro j m
      obtain ⟨a,b⟩ := mem_inter.mp m
      obtain ⟨u,v⟩ := mem_inter.mp a
      exact mem_inter.mpr ⟨u,mem_inter.mpr ⟨(mem_erase.mp v).2,b⟩⟩
    exact r.size.trans (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 b) _) _)

end
end Voronoi.Germ
