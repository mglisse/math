import Voronoi.Arbitrary.Chord

/-!
# Two directions of approach for each site sharing a foot
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open Frame

abbrev Rep (α : Type) := α × Bool

structure Target (L : α → Site R3) (T : Finset α) (x : R3)
    (i : α) (a : Bool) (z : R3) : Prop where
  unit : ‖z‖ = 1
  own : 0 < sign a * inner ℝ (L i).u z
  shared : ∀ j ∈ T, i ≠ j → (L i).foot x = (L j).foot x →
    |inner ℝ (L j).u z| < sign a * inner ℝ (L i).u z
  other : ∀ j ∈ T, (L i).foot x ≠ (L j).foot x →
    0 < inner ℝ ((L i).foot x - (L j).foot x) z

theorem toward (e : x ∈ ties L T) (hi : i ∈ T) (hj : j ∈ T)
    (d : (L i).foot x ≠ (L j).foot x) :
    0 < inner ℝ ((L i).foot x - (L j).foot x) (-(L i).residual x) := by
  rw [inner_neg_right,(L i).tie_dot (L j) x (e _ hi _ hj)]
  have l := norm_pos_iff.mpr (sub_ne_zero.mpr d)
  linarith only [sq_pos_of_pos l]

theorem target (e : x ∈ ties L T) (lines : Distinct L) (hi : i ∈ T)
    (a : Bool) : ∃ z, Target L T x i a z := by
  let u (r : ℝ) := -(L i).residual x + (r * sign a) • (L i).u
  have g : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j ∈ T, (L i).foot x ≠ (L j).foot x →
      0 < inner ℝ ((L i).foot x - (L j).foot x) (u r) := by
    refine T.eventually_all.mpr ?_
    intro j hj
    by_cases q : (L i).foot x = (L j).foot x
    · exact Eventually.of_forall fun _ h => (h q).elim
    have c : Continuous (fun r => inner ℝ ((L i).foot x - (L j).foot x) (u r)) := by
      unfold u
      fun_prop
    have b : 0 < inner ℝ ((L i).foot x - (L j).foot x) (u 0) := by
      simpa only [u,zero_mul,zero_smul,add_zero] using toward e hi hj q
    exact ((c.continuousAt (x:=0)).tendsto.eventually_const_lt b).mono fun _ m _ => m
  obtain ⟨r,k,p⟩ := ((g.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
  have pos : 0 < r := p
  have own : sign a * inner ℝ (L i).u (u r) = r := by
    simp only [u,inner_add_right,inner_neg_right,Site.residual_orth,real_inner_smul_right,
      Site.direction_sq]
    linear_combination r * sign_sq a
  have n : 0 < ‖u r‖ := by
    apply norm_pos_iff.mpr
    intro q
    rw [q,inner_zero_right,mul_zero] at own
    exact pos.ne own
  have m : sign a * inner ℝ (L i).u (direction (u r)) = ‖u r‖⁻¹ * r := by
    rw [direction,real_inner_smul_right,mul_left_comm,own]
  refine ⟨direction (u r),dir_unit n,by rw [m]; positivity,?_,?_⟩
  · intro j _ d same
    have f : inner ℝ (L j).u ((L i).residual x) = 0 := by
      rw [Site.residual,same]; exact (L j).residual_orth _
    have b : inner ℝ (L j).u (u r) = r * sign a * inner ℝ (L i).u (L j).u := by
      rw [show u r = _ from rfl,inner_add_right,inner_neg_right,f,neg_zero,zero_add,
        real_inner_smul_right,real_inner_comm (L i).u (L j).u]
    rw [m,direction,real_inner_smul_right,b,abs_mul,abs_of_pos (inv_pos.mpr n),
      abs_mul,abs_mul,abs_of_pos pos,abs_sign,mul_one]
    exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right pos (lines _ _ d _ same)) (inv_pos.mpr n)
  · intro j hj d
    rw [direction,real_inner_smul_right]
    exact mul_pos (inv_pos.mpr n) (k j hj d)

structure Aims (L : α → Site R3) (T : Finset α) (x : R3) (t : ℝ)
    (Z : Rep α → R3) : Prop where
  base : ∀ i ∈ T, ∀ b, Target L T x i b (Z (i,b))
  small : ∀ i ∈ T, ∀ b, ∀ j ∈ T, (L i).foot x ≠ (L j).foot x →
    3*t < inner ℝ ((L i).foot x - (L j).foot x) (Z (i,b))

theorem aims (e : x ∈ ties L T) (lines : Distinct L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Z, Aims L T x t Z := by
  choose! f g using fun i hi a => target e lines (i:=i) hi a
  let Z (v : Rep α) := f v.1 v.2
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ T, ∀ a : Bool, ∀ j ∈ T,
      (L i).foot x ≠ (L j).foot x →
      3*t < inner ℝ ((L i).foot x - (L j).foot x) (Z (i,a)) := by
    refine T.eventually_all.mpr fun i hi => eventually_all.mpr fun a => T.eventually_all.mpr ?_
    intro j hj
    by_cases q : (L i).foot x = (L j).foot x
    · exact Eventually.of_forall fun _ m => (m q).elim
    have b := (g i hi a).other j hj q
    have c : Continuous (fun t : ℝ => 3*t) := by fun_prop
    exact ((c.continuousAt (x:=0)).tendsto.eventually_lt_const
      (show 3*0 < inner ℝ ((L i).foot x - (L j).foot x) (Z (i,a)) by
        rwa [mul_zero])).mono fun _ m _ => m
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ s => ⟨Z,g,s⟩

end Voronoi.Arbitrary
