import Voronoi.GuardGrid.Rows

/-!
# Successive annuli from distinct groups
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}
variable {g : ι → ι} {w : E → ℕ}
variable {κ : Type} {T : Finset κ} {a₀ : κ → ι}

variable {γ : Type}

/-- Common intervals of groups have supplied one witness per edge.
Use an initial spare interval to control the diameter at the center. -/
structure Stack (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (g : ι → ι) (α : ℝ) (b : ℕ) (K : ℝ) (Q : γ → ι → Prop) where
  center : ι
  atCenter : center ∈ M
  A : Annuli (b+1) K
  low : ∀ t : Fin b, 10*d center ≤ A.lo t.succ
  obs : Fin b → γ → ι
  mem : ∀ t e, obs t e ∈ M
  hit : ∀ t e, Q e (obs t e)
  range : ∀ t e, dist (P (obs t e)) (P center) ∈ Set.Icc (A.lo t.succ) (A.hi t.succ)
  near : ∀ t e, α*d (obs t e) ≤ A.hi t.succ
  diff : ∀ t u, t < u → ∀ e v, g (obs t e) ≠ g (obs u v)

variable [LinearOrder κ] [Fintype κ] [Fintype γ] [Nonempty γ] {h : κ → γ → ι} {Q : γ → ι → Prop}

theorem Network.select (c : Network f M P d β G α g)
    (pack : Packing E ((2+2/α)*512/α) D) (pk : Packing E (64*K+2) n)
    (large : 1 < K) (start : 10 ≤ K*α) (size : amount (D*2+1) n (b+1) ≤ Fintype.card κ)
    (rank : Ranks f 0 w)
    (inside : ∀ i e, h i e ∈ M) (test : ∀ i e, Q e (h i e))
    (sorted : ∀ i j, i < j → ∀ u v, w (P (g (h i u))) < w (P (g (h j v)))) :
    Nonempty (Stack M P d g α b K Q) := by
  have diff (i j) (d : i ≠ j) (u v) : g (h i u) ≠ g (h j v) := by
    rcases lt_or_gt_of_ne d with l|l
    · exact fun e => (sorted _ _ l u v).ne (congrArg (w ∘ P) e)
    exact fun e => (sorted _ _ l v u).ne (congrArg (w ∘ P) e.symm)
  let V := fun i => univ.image (fun e => P (h i e))
  have a := c.rows pack inside diff sorted
  have small := (monotone (show univ.biUnion V ⊆ A from
    biUnion_subset.mpr a.inside)).trans (le_add_of_nonneg_right zero_le_one)
  have kp := zero_lt_one.trans large
  obtain ⟨O,m,B,_,_,_,s⟩ := annuli rank a kp pk (k:=b+1)
    (by simpa only [card_univ] using size) (add_pos_of_nonneg_of_pos (nonneg A) one_pos) small
  obtain ⟨i,_,u⟩ := mem_biUnion.mp m
  obtain ⟨e,_,rfl⟩ := mem_image.mp u
  choose v _ l using s
  have loc (t) (r) : dist (P (h (v t) r)) (P (h i e)) ∈ Set.Icc (B.lo t) (B.hi t) :=
    l t _ (mem_image_of_mem (fun r => P (h (v t) r)) (mem_univ r))
  have far (t) (r) : α*max (d (h (v t) r)) (d (h i e)) ≤ B.hi t := by
    have ne : v t ≠ i := by
      intro q
      have g := (B.lo_pos t).trans_le (loc t e).1
      rw [q,dist_self] at g
      exact lt_irrefl _ g
    exact (c.apart (inside _ _) (inside _ _) (diff _ _ ne _ _)).le.trans (loc t r).2
  refine ⟨⟨h i e,inside _ _,B,?_,fun t => h (v t.succ),fun _ _ => inside _ _,fun _ _ => test _ _,
    fun _ _ => loc _ _,?_,?_⟩⟩
  · intro j
    have a := mul_le_mul_of_nonneg_left (le_max_right _ _) c.low.le |>.trans (far 0 e)
    exact (mul_le_mul_of_nonneg_right start (c.pos _ (inside i e)).le).trans (by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left a kp.le).trans (B.gaps (Fin.succ_pos j)))
  · intro j r
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) c.low.le).trans (far _ _)
  intro j k jk r u
  refine diff _ _ ?_ _ _
  intro eq
  have p := loc j.succ e
  rw [eq] at p
  have h := mul_lt_mul_of_pos_right large ((B.lo_pos _).trans_le (B.valid j.succ))
  linarith only [h,p.2,(loc k.succ e).1,B.gaps (Fin.succ_lt_succ_iff.mpr jk)]

end
end Voronoi.GuardGrid
