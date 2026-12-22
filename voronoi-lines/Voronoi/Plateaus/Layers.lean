import Voronoi.Plateaus.Repeat

/-!
# Coloring the three measurements independently
-/

namespace Voronoi.Plateaus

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

structure Condition (S : Sample R3 χ) (K : ℝ) (a t : Finset S.label → ℝ) : Prop where
  compare : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j →
    a i*S.d i ≤ K*(a j*S.d j) ∧ 2*t i ≤ t j

theorem Condition.sub (p : Condition S K a t) (b : I ⊆ S.M) :
    Condition (S.within I b) K a t := ⟨fun _ m _ l => p.compare _ (b m) _ (b l)⟩

def cost (K J η : ℝ) := max K (10000000000000000*J*1000000/η)

theorem separated_bands (p : Setup c ε η J) (e : 1 ≤ n)
    (l : cost K J η ≤ unitCost η n*2^m) (pb : 0 < b) (pB : 0 < B)
    (col : Dyadic.color m b = Dyadic.color m B) (d : Dyadic.idx b < Dyadic.idx B) :
    K*b < B ∧
    10000000000000000*J*b ≤ η*(FixedWidth.fraction (unitCost η n)*B) ∧
    10000000000000000*J*b ≤ unitCost η n*B := by
  obtain ⟨r,v⟩ := budget p.ph e
  have g : (2:ℝ)^m*b < B := Dyadic.gap le_rfl pb pB col d
  have f := scale_up p.ph e ((le_max_right ..).trans l) pb g.le
  rw [div_mul_eq_mul_div,div_le_iff₀ p.ph] at f
  have b₀ : K ≤ (2:ℝ)^m := (le_max_left ..).trans
    (l.trans (mul_le_of_le_one_left (by positivity) (v.trans p.hc)))
  refine ⟨(mul_le_mul_of_nonneg_right b₀ pb.le).trans_lt g,?_,?_⟩
  · unfold FixedWidth.fraction
    linarith only [f]
  have z := mul_pos r pB
  linarith only [f,mul_le_mul_of_nonneg_right p.hc z.le,z]

def Qualified (K c J : ℝ) (S : Sample R3 χ) := ∃ a t, Group S c J a t ∧ Condition S K a t

theorem qualified (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (c₀ : 128000000*c ≤ 1) (pk : 2 ≤ K) :
    Guard.Bound (χ:=χ) (Qualified K c J) := by
  obtain ⟨k,l⟩ := plenty p.ph (cost K J η)
  have f := shades_small k
  refine (sorted V P p g).layers (f.mul (f.mul f)) ?_
  rintro S ⟨a,t,q,u⟩
  let m := Nat.log 2 (levels S.n)+k+1
  let w := fun i => a i*S.d i
  let h := fun i => (2:ℝ)^Dyadic.idx (w i)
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
    have r := separated_bands p pn big (pw _ mi) (pw _ mj)
      (congrArg (fun z => z.2.1) (co _ mi _ mj)) d
    exact ⟨r.1,r.2.2⟩
  refine ⟨a,t,h,q.sub b,p,c₀,v.1,v.2,fun _ _ => by unfold h; positivity,
    fun _ mi => Dyadic.band (pw _ mi) rfl,?_,fun _ mi _ mj e => (width _ mi _ mj e).2⟩
  intro i mi j mj e
  have pi := S.positive_d _ (b mi)
  have d := separated_bands p pn big pi (S.positive_d _ (b mj)) (congrArg Prod.fst (co _ mi _ mj)) e
  have y := u.compare _ (b mi) _ (b mj) d.1.le
  have z := separated_bands p pn big (q.pt _ (b mi)) (q.pt _ (b mj))
    (congrArg (fun z => z.2.2) (co _ mi _ mj)) (bands (q.pt _ (b mi)) y.2)
  exact ⟨(mul_le_mul_of_nonneg_right pk pi.le).trans d.1.le,
    le_of_not_gt (fun deny => (width _ mj _ mi deny).1.not_ge y.1),d.2.1,z.2.2⟩

end
end Voronoi.Plateaus
