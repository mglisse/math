import Voronoi.Windows.Split

/-!
# Three colors when neither derived scale needs to double
-/

namespace Voronoi.Windows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
open Plateaus (Again bands)
variable {u₀ : Finset S.label → ℝ}
structure Condition (S : Sample R3 χ) (K : ℝ) (a t : Finset S.label → ℝ) : Prop where
  compare : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j →
    a i*S.d i ≤ K*(a j*S.d j) ∧ t i ≤ K*t j

theorem Condition.sub (p : Condition S K a t) (b : I ⊆ S.M) :
    Condition (S.within I b) K a t := ⟨fun _ m _ l => p.compare _ (b m) _ (b l)⟩

def Qualified (K c J : ℝ) (S : Sample R3 χ) := ∃ a t, Group S c J a t ∧ Condition S K a t ∧ ∃ U, Travel.Cap S U

theorem qualified (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (c₀ : 128000000*c ≤ 1) (pk : 2 ≤ K)
    (tiny : 1000000*Width.cut (P.atQ 0)*c ≤ 1) :
    Guard.Bound (χ:=χ) (Qualified K c J) := by
  obtain ⟨k,l⟩ := plenty p.ph (Plateaus.cost K J η)
  have f := shades_small k
  refine (colored V P p g).layers (f.mul (f.mul f)) ?_
  rintro S ⟨a,t,q,u,U,cap⟩
  let m := Nat.log 2 (levels S.n)+k+1
  let w := fun i => a i*S.d i
  let h := fun i => (2:ℝ)^Dyadic.idx (w i)
  let H := fun i => (2:ℝ)^Dyadic.idx (t i)
  let z := fun i => (Dyadic.color m (S.d i),Dyadic.color m (w i),Dyadic.color m (t i))
  refine ⟨Fin (m+1) × Fin (m+1) × Fin (m+1),z,(card_le_univ _).trans ?_,?_⟩
  · simp [m,shades]
  intro x _
  let Y := S.piece z x
  have b : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have co (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M) : z i = z j :=
    (mem_fiber.mp mi).2.trans (mem_fiber.mp mj).2.symm
  have pw (i) (mi : i ∈ Y.M) : 0 < w i := mul_pos (q.pa _ (b mi)) (S.positive_d _ (b mi))
  have pn := levels_pos S.n
  have v := budget p.ph pn
  have big := l _ pn
  have width (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M) (e : h i < h j) :
      K*w i < w j ∧ 10000000000000000*J*w i ≤ unitCost η (levels S.n)*w j := by
    have d : Dyadic.idx (w i) < Dyadic.idx (w j) := by
      by_contra! deny
      exact e.not_ge (zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) deny)
    have r := Plateaus.separated_bands p pn big (pw _ mi) (pw _ mj)
      (congrArg (fun z => z.2.1) (co _ mi _ mj)) d
    exact ⟨r.1,r.2.2⟩
  have time (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M) (e : H i < H j) :
      K*t i < t j ∧ 10000000000000000*J*t i ≤ unitCost η (levels S.n)*t j := by
    have d : Dyadic.idx (t i) < Dyadic.idx (t j) := by
      by_contra! deny
      exact e.not_ge (zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) deny)
    have r := Plateaus.separated_bands p pn big (q.pt _ (b mi)) (q.pt _ (b mj))
      (congrArg (fun z => z.2.2) (co _ mi _ mj)) d
    exact ⟨r.1,r.2.2⟩
  have bound (i) (mi : i ∈ Y.M) : H i ≤ t i ∧ t i ≤ 2*H i :=
    Dyadic.band (q.pt _ (b mi)) rfl
  refine ⟨a,t,h,H,q.sub b,⟨fun _ mi => (bound _ mi).1,?_,U,cap.unit,
      fun _ mi => cap.near _ (b mi)⟩,p,c₀,v.1,v.2,fun _ _ => by unfold h; positivity,
    fun _ mi => Dyadic.band (pw _ mi) rfl,fun _ mi => ⟨by unfold H; positivity,(bound _ mi).2⟩,
    ?_,fun _ mi _ mj e => (width _ mi _ mj e).2,fun _ mi _ mj e => (time _ mi _ mj e).2⟩
  · intro i mi
    change 1000000*Width.cut (P.atQ 0)*S.d i ≤ H i
    rw [q.size _ (b mi)]
    have r := Width.pos_cut (P.atQ 0)
    have z : 2*(1000000*Width.cut (P.atQ 0)*a i) ≤ 1 := by
      linarith only [tiny,mul_le_mul_of_nonneg_left (q.small _ (b mi))
        (by linarith only [r] : 0 ≤ Width.cut (P.atQ 0)),mul_pos
          (by linarith only [r] : 0 < Width.cut (P.atQ 0)) (q.pa _ (b mi))]
    linarith only [mul_le_mul_of_nonneg_right z (q.pt _ (b mi)).le,(bound _ mi).2]
  intro i mi j mj e
  have pi := S.positive_d _ (b mi)
  have d := Plateaus.separated_bands p pn big pi (S.positive_d _ (b mj))
    (congrArg Prod.fst (co _ mi _ mj)) e
  have y := u.compare _ (b mi) _ (b mj) d.1.le
  exact ⟨(mul_le_mul_of_nonneg_right pk pi.le).trans d.1.le,
    le_of_not_gt (fun deny => (width _ mj _ mi deny).1.not_ge y.1),
    le_of_not_gt (fun deny => (time _ mj _ mi deny).1.not_ge y.2),d.2.1⟩

end
end Voronoi.Windows
