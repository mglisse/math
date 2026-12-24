import Voronoi.Stations.Intervals

/-!
# A single band of aspect ratios, from A to twice its square
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- Two consecutive gaps pay for the square of the lower aspect ratio. -/
theorem jumps (pa : 0 ≤ A) (pc : 0 ≤ C) (pm : 0 < M) (pd : 0 ≤ δ)
    (hi : T ≤ 2*A^2*d) (first : C*2*M*(M*d) ≤ δ*D)
    (second : A*D ≤ M*E) (third : A*E ≤ M*H) : C*T ≤ δ*H := by
  calc
    C*T ≤ C*(2*A^2*d) := mul_le_mul_of_nonneg_left hi pc
    _ ≤ δ*H := by
      apply le_of_mul_le_mul_left _ (pow_pos pm 2)
      calc
        _ = A^2*(C*2*M*(M*d)) := by ring
        _ ≤ A^2*(δ*D) := mul_le_mul_of_nonneg_left first (sq_nonneg _)
        _ = δ*A*(A*D) := by ring
        _ ≤ δ*A*(M*E) := mul_le_mul_of_nonneg_left second (by positivity)
        _ = δ*M*(A*E) := by ring
        _ ≤ δ*M*(M*H) := mul_le_mul_of_nonneg_left third (by positivity)
        _ = _ := by ring

open Travel

/-- All members of a subfamily use one value of A. The counting
constant is uniform, even if the band itself is very wide. -/
def law : Rule where
  ok d h M := ∃ A : ℝ, 0 ≤ A ∧ ∀ i ∈ M, A*d i ≤ d i^2/h i ∧ d i^2/h i ≤ 2*A^2*d i
  sub f s := by
    obtain ⟨A,p,w⟩ := f
    exact ⟨A,p,fun _ m => w _ (s m)⟩

theorem bound_at (j₀ : ℕ) : Guard.Bound (χ:=χ) law.applies (Agreement.Bound j₀) := by
  refine Rules.reduce_at j₀ _ ?_
  intro V P pv pz c ε η J p e l tiny
  have pc : 0 < Stations.factor J := mul_pos (by norm_num) p.jp
  let M := 2*Falling.threshold P
  have pm : 0 < M := mul_pos two_pos (Falling.threshold_pos _)
  obtain ⟨k,cost₀⟩ := plenty p.ph (Falling.amount P 2 (Stations.factor J*2*M))
  refine (Stations.prepared_at V P pv pz p e l tiny).partition (shades k 1) ?_
  rintro S ⟨a,t,q,⟨d,w,m₀,A,pa,ok⟩,U,cap⟩
  let m := Nat.log 2 1+k+1
  let z := fun i => Dyadic.color m (S.d i)
  refine ⟨Fin (m+1),z,(card_le_univ _).trans (by simp [m,shades]),?_⟩
  intro x _
  let Y := S.piece z x
  have b : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have pn : 1 ≤ (1 : ℕ) := le_rfl
  have diam (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M)
      (u : Dyadic.idx (S.d i) < Dyadic.idx (S.d j)) :=
    Falling.split_for p pn (cost₀ _ pn) (S.positive_d _ (b mi)) (S.positive_d _ (b mj))
      (show z i = z j from (mem_fiber.mp mi).2.trans (mem_fiber.mp mj).2.symm) u
  refine ⟨a,t,q.sub b,⟨U,cap.unit,fun _ m => cap.near _ (b m)⟩,?_,?_⟩
  · intro i mi j mj h
    change 1000000*S.d i ≤ unitCost η 1*S.d j
    have d := S.positive_d _ (b mi)
    linarith only [d,(diam _ mi _ mj (Plateaus.bands d h)).2.1]
  have band (i) (mi : i ∈ Y.M) : A*S.d i ≤ t i ∧ t i ≤ 2*A^2*S.d i := by
    have v := ok _ (b mi)
    rw [(m₀ _ (b mi)).2.2,(m₀ _ (b mi)).1] at v
    exact v
  intro i mi u mu k mk j mj e₁ e₂ _ e₃
  exact jumps pa pc.le pm (budget p.ph pn).1.le (band _ mi).2 (diam _ mi _ mu e₁).2.2
    ((band _ mu).1.trans (e₂.trans (Falling.ends P (b mk)).2))
    ((band _ mk).1.trans (e₃.trans (Falling.ends P (b mj)).2))

theorem bound : Guard.Bound (χ:=χ) law.applies := 
  (bound_at 1).classical_rate

end
end Voronoi.Precision
