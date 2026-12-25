import Voronoi.LocalAdvice.Spread

/-!
# Moving a comparison to the representative slope of a window
-/

namespace Voronoi.LocalAdvice

open Finset Exponent Exponent.Nearest Departure Arena Reach
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c i j : ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

theorem compare_at (a : Aligned f A u) (b : Aligned f A v) (x : 0 < A)
    (w : Aim f A B N α) (h : ∀ t ∈ Set.Icc A B, f.Stable (v.u-u.u) t)
    (ord : inner ℝ u.u N ≤ inner ℝ v.u N) : Axial.view f (4*A) u.u ≤ Axial.view f (4*A) v.u := by
  by_cases d : v.u = u.u
  · rw [d]
  have r : α ∈ Set.Icc A B := ⟨by linarith only [x,w.start],by linarith only [w.stop,w.pos]⟩
  have g : 4*A ∈ Set.Icc (4*A) α := ⟨le_rfl,by linarith only [x,w.start]⟩
  have y : α ∈ Set.Icc (4*A) α := ⟨g.2,le_rfl⟩
  rw [← sub_nonneg,← Axial.view_sub]
  refine (Departure.positive (fun t => Axial.view f t (v.u-u.u)) (by unfold Axial.view; fun_prop)
    ?_ y g (sign_at a b x w (h _ r) ord)).le
  intro t ht
  have j : A ≤ t := by linarith only [x,ht.1]
  have k : Angular.Window (1/1000) t 0 :=
    ⟨by norm_num,le_rfl,x.trans_le j,by linarith only [ht.2,w.small],
      by rw [abs_zero]; exact mul_nonneg (by norm_num) (x.le.trans j)⟩
  dsimp only
  rw [Axial.view_eq]
  exact Angular.distinct (small b x j) (small a x j) k (h _ ⟨j,ht.2.trans r.2⟩) d

theorem signed_at (a : Aligned f A u) (b : Aligned f A v) (x : 0 < A)
    (w : Aim f A B N α) (h : ∀ t ∈ Set.Icc A B, f.Stable (v.u-u.u) t)
    (sg : |s| = 1) (ord : s*inner ℝ u.u N ≤ s*inner ℝ v.u N) :
    s*Axial.view f (4*A) u.u ≤ s*Axial.view f (4*A) v.u := by
  rcases Arena.signs sg with rfl|rfl
  · simp only [one_mul] at ord ⊢
    exact compare_at a b x w h ord
  simp only [neg_one_mul,neg_le_neg_iff] at ord ⊢
  apply compare_at b a x w _ ord
  intro t ht
  rw [← neg_sub,Frame.Stable,inner_neg_left,inner_neg_left,mul_neg,← neg_add,abs_neg,abs_neg,abs_neg]
  exact h t ht

end
end Voronoi.LocalAdvice
