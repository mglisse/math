import Voronoi.Germ.Chords

/-!
# An exposed chord for every adjacent pair in the scalar order
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {u : R3}

def support (p u v : R3) (a b : ℝ) :=
  (a+b) • u + (2*(‖p‖^2 - ‖u‖^2*a*b)) • v

/-- After inversion the gap to a supporting chord factors as
a positive weight times a quadratic in the line coordinate. -/
theorem chord (g : z ≠ 0) (h : inner ℝ v (invPoint z) = 1/2)
    (o : inner ℝ u p = 0) (l : invPoint z = p + t • u) (a b : ℝ) :
    1 - inner ℝ (support p u v a b) z = ‖z‖^2 * ‖u‖^2 * ((t-a)*(t-b)) := by
  have d : ‖invPoint z‖^2 - inner ℝ (support p u v a b) (invPoint z) =
      ‖u‖^2 * ((t-a)*(t-b)) := by
    rw [support,inner_add_left,real_inner_smul_left,real_inner_smul_left,h,l,norm_add_sq_real,
      real_inner_smul_right,real_inner_comm u p,o,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,inner_add_right,o,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  rw [inv_norm g,invPoint,real_inner_smul_right] at d
  have b := congrArg (fun r : ℝ => ‖z‖^2 * r) d
  dsimp only at b
  rw [mul_sub,← mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr g)).ne',
    one_mul,← mul_assoc] at b
  exact b

def Exposed (L : α → Site R3) (V : Finset α) (x : R3) (i j : α) :=
  ∃ w, inner ℝ w ((L i).foot x) = inner ℝ w ((L j).foot x) ∧
    ∀ l ∈ V, l ≠ i → l ≠ j → inner ℝ w ((L l).foot x) < inner ℝ w ((L i).foot x)

structure OrderOn (L : α → Site R3) (T : Finset α) (x : R3) (k : α) (t : α → ℝ) :
    Prop where
  equal : ∀ i ∈ T.erase k, ∀ j ∈ T.erase k, t i = t j → (L i).foot x = (L j).foot x
  edge : ∀ i ∈ T.erase k, ∀ j ∈ T.erase k, ∀ V ⊆ T,
    (∀ l ∈ V, l ≠ k → l ≠ i → l ≠ j → 0 < (t l-t i)*(t l-t j)) →
      Exposed L V x i j

theorem order_exists (q : x ∈ ties L T) (h : Continues L T x) (m : k ∈ T)
    (a : Alone L T x k) (big : 2 ≤ T.card) : ∃ t, OrderOn L T x k t := by
  obtain ⟨e,ne,c⟩ := plane h
  let z (i : α) := (L i).foot x - (L k).foot x
  let v := (L k).residual x
  have nz (i) (mi : i ∈ T.erase k) : z i ≠ 0 :=
    sub_ne_zero.mpr (a i (mem_erase.mp mi).2 (mem_erase.mp mi).1.symm).symm
  have f (i) (mi : i ∈ T.erase k) : inner ℝ v (invPoint (z i)) = 1/2 :=
    inv_eq q (mem_erase.mp mi).2 m (sub_ne_zero.mp (nz i mi))
  have g (i) (mi : i ∈ T.erase k) : inner ℝ e (invPoint (z i)) = 0 := by
    rw [invPoint,real_inner_smul_right,real_inner_comm]
    unfold z
    rw [c _ (mem_erase.mp mi).2 _ m,mul_zero]
  have n := card_erase_of_mem m
  obtain ⟨l,ml⟩ := card_pos.mp (by omega : 0 < (T.erase k).card)
  obtain ⟨p,u,nu,o,eq⟩ := affine_line ne (g l ml) (f l ml)
  let t (i : α) := inner ℝ u (invPoint (z i)) / inner ℝ u u
  have line (i) (mi : i ∈ T.erase k) : invPoint (z i) = p + t i • u := eq _ (g i mi) (f i mi)
  refine ⟨t,?_,?_⟩
  · intro i mi j mj b
    have d := line i mi
    rw [b,← line _ mj] at d
    have r := congrArg invPoint d
    rw [inv_twice (nz i mi),inv_twice (nz j mj)] at r
    exact sub_left_inj.mp r
  intro i mi j mj V s gap
  let w := support p u v (t i) (t j)
  have d (r) (mr : r ∈ T.erase k) :
      1 - inner ℝ w (z r) = ‖z r‖^2 * ‖u‖^2 * ((t r-t i)*(t r-t j)) :=
    chord (nz r mr) (f _ mr) o (line _ mr) _ _
  have g' := d i mi
  have f' := d j mj
  simp only [sub_self,zero_mul,mul_zero] at g' f'
  unfold z at g' f'
  rw [inner_sub_right] at g' f'
  refine ⟨w,by linarith only [g',f'],?_⟩
  intro r mr ri rj
  by_cases rk : r = k
  · subst r
    linarith only [g']
  have p := mem_erase.mpr ⟨rk,s mr⟩
  have b : 0 < 1 - inner ℝ w (z r) := by
    rw [d _ p]
    exact mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (nz _ p)))
      (sq_pos_of_pos (norm_pos_iff.mpr nu))) (gap _ mr rk ri rj)
  unfold z at b
  rw [inner_sub_right] at b
  linarith only [b,g']

end
end Voronoi.Germ
