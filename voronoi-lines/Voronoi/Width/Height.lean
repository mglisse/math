import Voronoi.Width.Order

/-!
# The part read by altitude in one direction chart
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {χ : Option ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q k n m b l : ℕ} {S : Sample E χ} {N : E}
variable {p : Polar.Test E q χ} {H K D : ℝ} {i j : Finset S.label}
variable {X : Finset S.label → E} {g : Finset S.label → Finset S.label}

namespace Scene
variable (s : Scene p H S X g)
include s

theorem close_count (hj : j ∈ S.M) {w : Annuli b K} {R : ℝ} (enough : 32*cut p*R < K)
    (pk : 0 < K) (f : Fin n → Fin b) (mono : StrictMono f)
    (check : ∀ {T : Sample E χ} {N : E}, Tall.Band T N (2*radius p) →
      ∀ B : Series T (T.Z N) n R, Sparse univ B.record q l) :
    Sparse univ (fun x y => ∀ t, observation S X g j p w true (f t) x y) q l := by
  let G := fun x y => ∀ t, observation S X g j p w true (f t) x y
  by_cases some : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => some ⟨x,y,h⟩
  let U := S.M.filter fun i => place S X g j i ≤ cut p * width S i
  have sub : U ⊆ S.M := filter_subset _ _
  have low (i) (hi : i ∈ U) : place S X g j i ≤ cut p * width S i := (mem_filter.mp hi).2
  obtain ⟨x,y,h⟩ := some
  have full (t) : ∃ i ∈ U, place S X g j i ∈ Set.Icc (w.lo (f t)) (w.hi (f t)) := by
    obtain ⟨i,u,v,r⟩ := h t
    exact ⟨i,mem_filter.mpr ⟨u.mem,of_decide_eq_true r⟩,v⟩
  obtain ⟨B,e⟩ := s.near_series hj sub low enough pk f mono full
  refine (check (s.on_band hj sub low) B).mono ?_
  intro a c h' t
  obtain ⟨i,u,v,r⟩ := h' t.rev
  have m : i ∈ U := mem_filter.mpr ⟨u.mem,of_decide_eq_true r⟩
  refine ⟨i,?_,m,u.left,u.right,u.ne⟩
  rw [e]
  exact mem_filter.mpr ⟨m,v⟩

theorem far_count (hj : j ∈ S.M) {w : Annuli b K} (large : 32*p.K ≤ K)
    (f : Fin p.b → Fin b) (mono : StrictMono f)
    (prior : ∀ t, 100*width S j ≤ w.lo (f t)) (check : p.Controls S l) :
    Sparse univ (fun x y => ∀ t, observation S X g j p w false (f t) x y) q l := by
  have gaps {t u : Fin p.b} (lt : t < u) : p.K*(4*w.hi (f t)) ≤ w.lo (f u)/8 := by
    have e := (w.lo_pos (f t)).trans_le (w.valid _)
    linarith only [mul_le_mul_of_nonneg_right large e.le,w.gaps (mono lt)]
  have c := check _ (s.base.unit _ (s.net.mem _ hj)) (fun t => w.lo (f t)/8)
    (fun t => 4*w.hi (f t)) (fun t => by linarith only [w.lo_pos (f t)])
    (fun t => by linarith only [w.lo_pos (f t),w.valid (f t)]) (fun _ _ lt => gaps lt)
  refine c.mono ?_
  intro x y h t
  obtain ⟨i,u,⟨a,b⟩,r⟩ := h t
  have m := (lt_of_not_ge (of_decide_eq_false r)).le
  have z := s.far u.mem hj (t:=place S X g j i) rfl ((prior t).trans a) m
  obtain ⟨v,d⟩ := z x u.left
  have e := (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 8)).trans v.lower
  refine ⟨i,⟨u,(half_pos (S.positive_r _ u.mem)).trans_le v.low,?_,v.upper.trans d,?_⟩,
    e,v.upper.trans (mul_le_mul_of_nonneg_left b (by norm_num))⟩
  · exact lt_of_lt_of_le (div_pos (w.lo_pos _) (by norm_num)) e
  · exact fun a ha => (z a (u.mem_of ha)).1.small

end Scene

end
end Voronoi.Width
