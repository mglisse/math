import Voronoi.Stations.Pieces
import Voronoi.Falling.RowsGap
import Voronoi.Travel.Rules

/-!
# Making groups from diameter rows alone
-/

namespace Voronoi.Stations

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

def factor (J : ℝ) := 10000000000000000*J

def Prepared (P : Angles χ) (c η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t, Group S c J a t ∧ (∃ U, Travel.Cap S U) ∧
  (∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j → 1000000*S.d i ≤ unitCost η 1*S.d j) ∧
  Falling.Arranged.Across P S t (factor J) (unitCost η 1)

theorem prepared_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (p₀ : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) (tiny : Falling.threshold P*c ≤ 1) :
    Guard.Bound (χ:=χ) (Prepared P c η J) (Agreement.Bound j₀) := by
  refine (grouped_at V P pv pz p₀ low).partition 3 ?_
  rintro S ⟨a,t,d,faces,u,h⟩
  have v := Paths.budget p₀.ph (by decide : 1 ≤ (1:ℕ))
  obtain ⟨r,m⟩ := Falling.Arranged.by_pressure (fun _ mi => Falling.strict_of_group d tiny mi)
    faces h
  refine ⟨Fin 3,r,(card_le_univ _).trans (by simp),?_⟩
  intro i mi
  obtain ⟨g,b,cross⟩ := m _ mi
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨a,t,g,unitCost η 1,⟨d.sub sub,p₀,l,v.1,v.2,fun _ x _ y => u _ (sub x) _ (sub y),?_⟩,b⟩
  intro j hj k hk eq
  unfold factor at cross
  exact cross _ hj _ hk eq

theorem prepared (V : Motion χ) (P : Angles χ) (p₀ : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) (tiny : Falling.threshold P*c ≤ 1) :
    Guard.Bound (χ:=χ) (Prepared P c η J) := 
  (prepared_at V P (V.slow _).iterated P.slow.iterated p₀ low l tiny).classical_rate

open Travel

/-- Only pressure decreases are limited. -/
def law (K : ℝ) : Rule where
  ok d h M := ∀ i ∈ M, ∀ j ∈ M, K*d i ≤ d j → d i^2/h i ≤ K*(d j^2/h j)
  sub f s := fun _ m _ l => f _ (s m) _ (s l)

theorem bound_at (j₀ : ℕ) (pk : 2 ≤ K) : Guard.Bound (χ:=χ) (law K).applies (Agreement.Bound j₀) := by
  refine Rules.reduce_at j₀ _ ?_
  intro V P pv pz c ε η J p e l tiny
  have hp : 0 < K := by linarith only [pk]
  have pc : 0 < factor J := mul_pos (by norm_num) p.jp
  obtain ⟨k,cost₀⟩ := plenty p.ph (Falling.amount P K (factor J*K))
  refine (prepared_at V P pv pz p e l tiny).partition (shades k 1) ?_
  rintro S ⟨a,t,q,⟨d,w,m₀,ok⟩,U,cap⟩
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
  refine Falling.Arranged.across hp pc ?_
  intro i mi j mj u
  obtain ⟨r,_,y⟩ := diam _ mi _ mj u
  have lo := ok _ (b mi) _ (b mj) (by
    rw [(m₀ _ (b mi)).1,(m₀ _ (b mj)).1]
    exact r.le)
  rw [(m₀ _ (b mi)).2.2,(m₀ _ (b mj)).2.2] at lo
  exact ⟨lo,(mul_le_mul_of_nonneg_left (Falling.ends P (b mi)).2
    (mul_pos pc hp).le).trans y⟩

theorem bound (pk : 2 ≤ K) : Guard.Bound (χ:=χ) (law K).applies := 
  (bound_at 1 pk).classical_rate

end
end Voronoi.Stations
