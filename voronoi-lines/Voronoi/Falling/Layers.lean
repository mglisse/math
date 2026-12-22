import Voronoi.Falling.RowsGap
import Voronoi.Travel.Rules

/-!
# Applying the diameter and width colors
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def law (K : ℝ) : Rule where
  ok d h M := ∀ i ∈ M, ∀ j ∈ M, K*d i ≤ d j → h j ≤ K*h i
  sub f s := fun _ m _ l => f _ (s m) _ (s l)

theorem bound (pk : 2 ≤ K) : Guard.Bound (χ:=none) (law K).applies := by
  refine Travel.Rules.reduce _ ?_
  intro V P c ε η J p e l tiny
  obtain ⟨k,cost₀⟩ := plenty p.ph (rate P K η J)
  have f := shades_small k
  refine (sorted V P p e).layers (f.mul f) ?_
  rintro S ⟨a,t,q,⟨d,w,m₀,ok⟩,U,cap⟩
  let m := Nat.log 2 (levels S.n)+k+1
  let h := fun i => (2:ℝ)^Dyadic.idx (w i)
  let z := fun i => (Dyadic.color m (S.d i),Dyadic.color m (w i))
  refine ⟨Fin (m+1) × Fin (m+1),z,(card_le_univ _).trans ?_,?_⟩
  · simp [m,shades]
  intro x _
  let Y := S.piece z x
  have b : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have co (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M) : z i = z j :=
    (mem_fiber.mp mi).2.trans (mem_fiber.mp mj).2.symm
  have pw (i) (mi : i ∈ Y.M) : 0 < w i := by
    rw [(m₀ _ (b mi)).2.1]
    exact mul_pos (q.pa _ (b mi)) (S.positive_d _ (b mi))
  have pn := levels_pos S.n
  have v := Paths.budget p.ph pn
  have big := cost₀ _ pn
  have width (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M) (u : h j < h i) :
      K*w j < w i ∧ 20000000*w j ≤ unitCost η (levels S.n)*w i := by
    have d : Dyadic.idx (w j) < Dyadic.idx (w i) := by
      by_contra! deny
      exact u.not_ge (zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) deny)
    have r := split p pn big (pw _ mj) (pw _ mi) (congrArg Prod.snd (co _ mj _ mi)) d
    exact ⟨r.1,r.2.1⟩
  have diam (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M)
      (u : Dyadic.idx (S.d i) < Dyadic.idx (S.d j)) :=
    split p pn big (S.positive_d _ (b mi)) (S.positive_d _ (b mj))
      (congrArg Prod.fst (co _ mi _ mj)) u
  have rows : Rows Y c ε η J a t h := by
    refine ⟨q.sub b,p,l,fun _ _ => by unfold h; positivity,?_,?_,?_⟩
    · intro i mi
      change h i ≤ a i*S.d i ∧ a i*S.d i ≤ 2*h i
      rw [← (m₀ _ (b mi)).2.1]
      exact Dyadic.band (pw _ mi) rfl
    · intro i mi j mj r
      have g := (diam _ mi _ mj (Plateaus.bands (S.positive_d _ (b mi)) r)).1
      have lo := ok _ (b mi) _ (b mj) (by
        rw [(m₀ _ (b mi)).1,(m₀ _ (b mj)).1]
        exact g.le)
      by_contra! deny
      exact (width _ mj _ mi deny).1.not_ge lo
    intro i mi j mj r
    change 10000000*(a j*S.d j) ≤ _
    rw [← (m₀ _ (b mj)).2.1]
    have hi : w i ≤ 2*h i := (Dyadic.band (pw _ mi) rfl).2
    linarith only [(width _ mi _ mj r).2,mul_le_mul (v.2.trans p.eh) hi (pw _ mi).le p.pe.le]
  refine ⟨a,t,h,rows,v.1,v.2,⟨U,cap.unit,fun _ m => cap.near _ (b m)⟩,
    fun _ mi => rows.strict tiny mi,?_⟩
  intro i mi j mj u
  obtain ⟨r,s,y⟩ := diam _ mi _ mj u
  have d := S.positive_d _ (b mi)
  refine ⟨?_,rows.monotone_t mi mj ((mul_le_mul_of_nonneg_right pk d.le).trans r.le),?_⟩
  · change 1000000*S.d i ≤ unitCost η (levels S.n)*S.d j
    linarith only [s,d]
  exact (mul_le_mul_of_nonneg_left (ends P (b mi)).2 (cost_pos p).le).trans y

end
end Voronoi.Falling
