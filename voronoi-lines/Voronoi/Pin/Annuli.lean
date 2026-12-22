import Voronoi.Pin.Join

/-!
# Annuli whose distance dominates the contact diameter
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O X Y U V : R3} {a d m r s c θ τ ε δ σ A B C H T K M R ρ κ : ℝ}
variable {n q b D k₀ : ℕ} {P : Angles}
variable {f : ℕ → ℕ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset ((R3 × R3) × ℝ)} {𝒢 : Anchors.Grid L} {w : (R3 × R3) × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

abbrev Table (S : Sample R3) (N : R3) (θ ρ : ℝ)
    (z : Finset S.label → R3) (g : Finset S.label → Finset S.label)
    (b : ℕ) (T : ℝ) (E : Finset (S.label × S.label)) :=
  GuardGrid.Stack S.M (plot (stretch N θ) S.d z) S.d g (ρ/100) b T
    (fun (e : ↥E) i => S.Hit i e.val.1 e.val.2)

variable (d₀ : Table S N θ ρ z g b T E)

def side (c : Bool) (t : Fin b) (x y : S.label) :=
  ∃ e : ↥E, S.Hit (d₀.obs t e) x y ∧
    decide (dist (plot (stretch N θ) S.d z (d₀.obs t e))
      (plot (stretch N θ) S.d z d₀.center) ≤ 100*S.d (d₀.obs t e)) = c

theorem away (a : Sites τ θ ρ N S z) (m : i ∈ S.M) (h : x ∈ i)
    (l : 100*S.d i < dist (plot (stretch N θ) S.d z i) (plot (stretch N θ) S.d z d₀.center))
    (p : 10*S.d d₀.center ≤ dist (plot (stretch N θ) S.d z i) (plot (stretch N θ) S.d z d₀.center)) :
    let r := dist (plot (stretch N θ) S.d z i) (plot (stretch N θ) S.d z d₀.center)
    dist (stretch N θ (S.Q i x)) (stretch N θ (z d₀.center)) ∈ Set.Icc (r/2) (2*r) := by
  let L := stretch N θ
  let P := plot L S.d z
  have v := S.positive_d i m
  have u := S.positive_d _ d₀.atCenter
  have eq : dist (P i) (P d₀.center) = dist (L (z i)) (L (z d₀.center)) := by
    have r : |S.d i-S.d d₀.center| < dist (P i) (P d₀.center) := by
      rw [abs_lt]
      constructor <;> linarith only [v,u,l,p]
    unfold P at r ⊢
    rw [plots] at r ⊢
    exact max_eq_left (le_of_not_gt (fun e => r.not_ge (max_le e.le le_rfl)))
  constructor <;> linarith only [eq,l,v,a.spread m h,dist_triangle (L (S.Q i x)) (L (z i)) (L (z d₀.center)),
    dist_triangle_left (L (z i)) (L (z d₀.center)) (L (S.Q i x)),dist_comm (L (z d₀.center)) (L (S.Q i x))]

theorem far (a : Sites τ θ ρ N S z) (V : Motion) (gap : 800 < T)
    (s : Fin b) (r : Fin V.need → Fin b) (mono : StrictMono r) (first : ∀ t, s < r t) :
    Sparse univ (fun x y => side d₀ false s x y ∧ ∀ t, side d₀ false (r t) x y)
      q (V.price V.need (levels S.n)) := by
  let O := z d₀.center
  let W := S.inUnits O one_pos
  refine V.cover q (S:=W) le_rfl (a:=fun t => d₀.A.lo (r t).succ/4)
    (z:=fun t => 2*d₀.A.hi (r t).succ) ?_ ?_ ?_ ?_
  · intro t; linarith only [d₀.A.lo_pos (r t).succ]
  · intro t; linarith only [d₀.A.lo_pos (r t).succ,d₀.A.valid (r t).succ]
  · intro t u lt
    linarith only [d₀.A.gaps (Fin.succ_lt_succ_iff.mpr (mono lt)),mul_lt_mul_of_pos_right gap
      ((d₀.A.lo_pos (r t).succ).trans_le (d₀.A.valid (r t).succ))]
  intro x y g t
  obtain ⟨f,k,b⟩ := g.1
  obtain ⟨e,h,c⟩ := g.2 t
  refine ⟨_,⟨h.mem,h.left,h.right,h.ne⟩,?_⟩
  intro w hw
  obtain ⟨l,u⟩ := d₀.range (r t) e
  obtain ⟨i,j⟩ := away d₀ a h.mem (h.mem_of hw) (lt_of_not_ge (of_decide_eq_false c)) ((d₀.low _).trans l)
  have v := d₀.range s f
  have z₀ := (away d₀ a k.mem (k.mem_of hw) (lt_of_not_ge (of_decide_eq_false b))
    ((d₀.low _).trans v.1)).2
  let X := S.Q (d₀.obs (r t) e) w
  let Y := S.Q (d₀.obs s f) w
  let L := stretch N θ
  have tri := dist_triangle (L X) (L Y) (L O)
  rw [a.gauge.along _ h.mem _ k.mem _ (h.mem_of hw) (k.mem_of hw)] at tri
  change ‖(S.inUnits O one_pos).Q _ w‖ ∈ _
  rw [Set.mem_Icc,Sample.shift]
  constructor
  · linarith only [l,i,z₀,v.2,((d₀.A.lo_pos s.succ).trans_le (d₀.A.valid s.succ)),tri,dist_triangle_right X Y O,a.gauge.expand Y O,
      d₀.A.gaps (Fin.succ_lt_succ_iff.mpr (first t)),mul_lt_mul_of_pos_right gap
        ((d₀.A.lo_pos s.succ).trans_le (d₀.A.valid s.succ))]
  linarith only [j,u,a.gauge.expand X O]

end
end Voronoi.Pin
