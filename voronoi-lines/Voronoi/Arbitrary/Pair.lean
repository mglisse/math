import Voronoi.Arbitrary.Intervals

/-!
# Uniqueness and propagation of a pair feature at a continuing tie
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

def Alone (L : α → Site R3) (T : Finset α) (x : R3) (i : α) :=
  ∀ j ∈ T, i ≠ j → (L i).foot x ≠ (L j).foot x

theorem separate_of_alone (i : ∀ a ∈ S, Alone L T x a) (sub : S ⊆ T) :
    Separate L S x := fun a ha b hb => i a ha b (sub hb)

theorem triple_of_pair (h : x ∈ ties L T)
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Alone L T x i) (b : Alone L T x j) :
    Triple L {i,j,k} x := by
  refine ⟨triple_card ij ik jk,sub_ties h (triple_sub hi hj hk),?_⟩
  have u := a j hj ij
  have v := a k hk ik
  have w := b k hk jk
  intro l hl m hm d
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl hm
  rcases hl with rfl|rfl|rfl <;> rcases hm with rfl|rfl|rfl <;>
    first | exact (d rfl).elim | exact u | exact v | exact w | exact u.symm | exact v.symm |
      exact w.symm

def PairPatch (L : α → Site R3) (T : Finset α) (i j : α) (y : R3) :=
  Outside L T y ∧
  ∀ k ∈ T, k ∉ ({i,j} : Finset α) → y ∈ ties L {i,j,k} → y ∈ ties L T

theorem pair_patch [Fintype α] (c : Continues L T x) (h : Exact L T x)
    (hi : i ∈ T) (hj : j ∈ T) (ij : i ≠ j)
    (a : Alone L T x i) (b : Alone L T x j) :
    ∀ᶠ y in 𝓝 x, PairPatch L T i j y := by
  refine (outside_near h).and (T.eventually_all.mpr ?_)
  intro k hk
  by_cases z : k ∈ ({i,j} : Finset α)
  · exact Eventually.of_forall fun _ g => (g z).elim
  have ik : i ≠ k := fun e => z (e ▸ (by simp : i ∈ ({i,j} : Finset α)))
  have jk : j ≠ k := fun e => z (e ▸ (by simp : j ∈ ({i,j} : Finset α)))
  have tri := triple_of_pair h.tied hi hj hk ij ik jk a b
  exact (c.all (triple_sub hi hj hk) tri).mono fun _ e _ => e

theorem exact_arc {o : Order3 U} (sub : U ⊆ T) {g : ℝ → R3}
    (con : ContinuousOn g (Set.Icc 0 1)) (start : g 0 = y)
    (hy : Exact L {o.i,o.j} y) (hz : Weak L {o.i,o.j} z)
    (arc : ∀ t ∈ Set.Icc (0:ℝ) 1, PairPatch L T o.i o.j (g t) ∧ o.box v x L (g t) =
       (1-t) • o.box v x L y + t • o.box v x L z) :
    ∀ t ∈ Set.Ico (0:ℝ) 1, Exact L {o.i,o.j} (g t) := by
  have hi : o.i ∈ ({o.i,o.j} : Finset α) := by simp
  have hj : o.j ∈ ({o.i,o.j} : Finset α) := by simp
  have hk : o.k ∉ ({o.i,o.j} : Finset α) := by simp [o.ik.symm,o.jk.symm]
  have patch (t) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      (g t ∈ ties L {o.i,o.j}) ∧ g t ∉ ties L T := by
    have d := (arc _ (Set.Ico_subset_Icc_self ht)).2
    have a := congrArg Prod.fst d
    have b := congrArg (fun w : Z => w.2.1) d
    simp only [Order3.box,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b
    constructor
    · exact tie_two.mpr (sub_eq_zero.mp (by rw [a,hy.tie hj hi,hz.tied o.j hj o.i hi]; ring))
    · intro e
      have neg : (1-t) * ((L o.k).score y - (L o.i).score y) +
          t * ((L o.k).score z - (L o.i).score z) < 0 :=
        add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2)
          (sub_neg.mpr (hy.strict hi hk))) (mul_nonpos_of_nonneg_of_nonpos ht.1
          (sub_nonpos.mpr (hz _ hi _)))
      exact neg.ne (b.symm.trans (sub_eq_zero.mpr (e _ (sub o.right) _ (sub o.left))))
  intro t ht
  apply Exact.of_ties ⟨_,hi⟩ (patch _ ht).1
  intro l hl k hnk
  by_cases kT : k ∈ T
  · rw [(patch _ ht).1 l hl o.i hi]
    have good (s) (hs : s ∈ Set.Ico (0:ℝ) 1) : (L o.i).score (g s) - (L k).score (g s) ≠ 0 := by
      intro e
      have ik : o.i ≠ k := fun m => hnk (m ▸ hi)
      have jk : o.j ≠ k := fun m => hnk (m ▸ hj)
      let w : Order3 {o.i,o.j,k} := ⟨_,_,_,o.ij,ik,jk,rfl⟩
      exact (patch _ hs).2 ((arc _ (Set.Ico_subset_Icc_self hs)).1.2 k kT hnk
        (w.tied.mpr ⟨tie_two.mp (patch _ hs).1,(sub_eq_zero.mp e).symm⟩))
    refine sub_pos.mp (positive_along
      (f:=fun s => (L o.i).score (g s) - (L k).score (g s))
      (((score_cont (L o.i)).comp_continuousOn con).sub
        ((score_cont (L k)).comp_continuousOn con)) ?_ good ht)
    simp only [start]
    exact sub_pos.mpr (hy.strict hi hnk)
  · have lT : l ∈ T := by
      rcases Finset.mem_insert.mp hl with rfl|e
      · exact sub o.left
      · rw [Finset.mem_singleton.mp e]; exact sub o.mid
    exact (arc t (Set.Ico_subset_Icc_self ht)).1.1 _ lT k kT

theorem pair_incident [Fintype α] (c : Continues L T x) (h : Exact L T x)
    (hi : i ∈ T) (hj : j ∈ T) (ij : i ≠ j) (hk : k ∈ T) (ik : i ≠ k) (jk : j ≠ k)
    (a : Alone L T x i) (b : Alone L T x j) :
    Incident L {i,j} x := by
  let o : Order3 {i,j,k} := ⟨i,j,k,ij,ik,jk,rfl⟩
  have tri := triple_of_pair h.tied hi hj hk ij ik jk a b
  obtain ⟨ch⟩ := o.chart tri
  obtain ⟨V,v,m⟩ := ch.join tri.equal (pair_patch c h hi hj ij a b)
  intro p d
  obtain ⟨y,hy,comp⟩ := mem_closure_iff_nhds.mp d _ v
  filter_upwards [v] with z hz
  obtain ⟨g,con,l,r,int⟩ := m y hy z hz
  have both (w : Weak L {i,j} z) := reach con l r (exact_arc (o:=o) (triple_sub hi hj hk)
    con l (member_exact comp) w int) comp
  exact ⟨fun w => (both w).1,fun e => (both e.weak).2 e⟩

end Voronoi.Arbitrary
