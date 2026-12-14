import Voronoi.Features.LinearChart

/-!
# Three different feet on a sphere always give rank two
-/

namespace Voronoi.Exponent.Nearest

open Set Filter Finset
open scoped Classical Topology

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}

/-- Project the first chord onto the orthogonal complement of
the second. The common-sphere equations rule out collinearity. -/
theorem dual_chord {u v r : E} (a : u ≠ 0) (b : v ≠ 0) (d : u ≠ v)
    (hu : 2*inner ℝ u r = ‖u‖^2) (hv : 2*inner ℝ v r = ‖v‖^2) :
    ∃ w : E, inner ℝ u w = 1 ∧ inner ℝ v w = 0 := by
  have p := pow_ne_zero 2 (norm_ne_zero_iff.mpr b)
  let c := inner ℝ v u / ‖v‖^2
  let z := u - c • v
  have perp : inner ℝ v z = 0 := by
    rw [show z = u - c • v from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,show c = inner ℝ v u / ‖v‖^2 from rfl,div_mul_cancel₀ _ p,sub_self]
  have ne : z ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    have g : c * ‖v‖^2 = c^2 * ‖v‖^2 := by
      rw [eq,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hu
      linarith only [hu,congrArg (fun t => c*t) hv]
    have w := mul_right_cancel₀ p g
    rcases mul_eq_zero.mp (show c * (c-1) = 0 by nlinarith only [w]) with h|h
    · exact a (by rw [eq,h,zero_smul])
    · exact d (by rw [eq,sub_eq_zero.mp h,one_smul])
  have pair : inner ℝ u z = ‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [show z = u - c • v from rfl]
    rw [inner_sub_left,real_inner_smul_left,perp,mul_zero,sub_zero]
  refine ⟨(‖z‖^2)⁻¹ • z,?_,?_⟩
  · rw [real_inner_smul_right,pair,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))]
  · rw [real_inner_smul_right,perp,mul_zero]

theorem Exact.chord (h : Exact L T x) (hi : i ∈ T) (hj : j ∈ T) :
    2 * inner ℝ ((L i).foot x - (L j).foot x) ((L j).residual x) =
      ‖(L i).foot x - (L j).foot x‖^2 := by
  have w := (L j).tie_dot (L i) x (h.tie hj hi)
  rw [norm_sub_rev,inner_sub_left] at w
  rw [inner_sub_left]
  linarith only [w]

theorem Exact.isolate (h : Exact L T x) (small : T.card ≤ 3)
    (dist : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (L i).foot x ≠ (L j).foot x) (hi : i ∈ T) :
    ∃ w : E, ∀ j ∈ T, j ≠ i → inner ℝ ((L i).foot x - (L j).foot x) w = 1 := by
  have n := card_erase_of_mem hi
  have one (j) (hj : j ∈ T.erase i) :=
    sub_ne_zero.mpr (dist i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  rcases (show (T.erase i).card = 0 ∨ (T.erase i).card = 1 ∨ (T.erase i).card = 2 by
    omega) with z|s|p
  · exact ⟨0,fun j hj d => False.elim (notMem_empty j
      (card_eq_zero.mp z ▸ (mem_erase.mpr ⟨d,hj⟩ : j ∈ T.erase i)))⟩
  · obtain ⟨j,e⟩ := card_eq_one.mp s
    have b := one j (by rw [e]; exact mem_singleton_self _)
    let u := (L i).foot x - (L j).foot x
    refine ⟨(‖u‖^2)⁻¹ • u,?_⟩
    intro k hk d
    have g : k ∈ T.erase i := mem_erase.mpr ⟨d,hk⟩
    rw [e,Finset.mem_singleton] at g
    rw [g,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr b))
  · obtain ⟨j,k,d,e⟩ := card_eq_two.mp p
    have v : j ∈ T.erase i := by rw [e]; simp
    have u : k ∈ T.erase i := by rw [e]; simp
    have hj := (mem_erase.mp v).2
    have hk := (mem_erase.mp u).2
    obtain ⟨w,b,c⟩ := dual_chord (one _ v)
      (sub_ne_zero.mpr (dist k hk j hj d.symm))
      (fun h => one _ u (sub_eq_zero.mpr (sub_left_inj.mp h)))
      (h.chord hi hj) (h.chord hk hj)
    refine ⟨w,?_⟩
    intro l hl m
    have g : l ∈ T.erase i := mem_erase.mpr ⟨m,hl⟩
    rw [e,Finset.mem_insert,Finset.mem_singleton] at g
    rcases g with rfl|rfl
    · exact b
    · rw [inner_sub_left] at b c ⊢
      linarith only [b,c]

theorem Exact.regular (h : Exact L T x) (small : T.card ≤ 3)
    (dist : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (L i).foot x ≠ (L j).foot x) :
    Regular L T x := by
  choose! v d using fun i hi => h.isolate small dist (i:=i) hi
  intro c
  refine ⟨∑ k ∈ T, c k • v k,?_⟩
  intro i hi j hj
  have e (k) (hk : k ∈ T) (l) (hl : l ∈ T) :
      inner ℝ ((L k).foot x - (L l).foot x) (v k) = if k = l then 0 else 1 := by
    split_ifs with r
    · rw [r,sub_self,inner_zero_left]
    · exact d k hk l hl (Ne.symm r)
  have g (k) (hk : k ∈ T) :
      inner ℝ ((L i).foot x - (L j).foot x) (c k • v k) =
        (if k = i then c k else 0) - (if k = j then c k else 0) := by
    rw [real_inner_smul_right,show (L i).foot x - (L j).foot x =
      ((L k).foot x - (L j).foot x) - ((L k).foot x - (L i).foot x) by abel,
      inner_sub_left,e k hk j hj,e k hk i hi]
    split_ifs <;> ring
  rw [inner_sum,Finset.sum_congr rfl g,Finset.sum_sub_distrib]
  simp [hi,hj]

end Voronoi.Exponent.Nearest
