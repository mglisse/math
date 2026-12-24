import Voronoi.Rising.Terminal
import Voronoi.Rising.Board

/-!
# Counting by increasing spatial width and then by normal
-/

namespace Voronoi.Rising

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3} {B₀ : Stations.Data S.label}
variable {F₀ : Finset (Finset S.label)}

variable {p : Units P c ε η J K}

def Ready (P : Angles χ) (c ε η J K : ℝ) (S : Sample R3 χ) :=
  ∃ B w U, Scale S c ε η J K B w ∧
    ∀ I (b : I ⊆ S.M) D, 0 < D → (∀ i ∈ I, w i ∈ Set.Icc D (2*D)) →
    ∀ Z, (∀ i ∈ I, ∀ x ∈ i, dist (S.Q i x) Z ≤ 2*w i) →
    Travel.Range (P.atQ (levels S.n)) (S.within I b) (base P*(2*D)) (2*D) U

namespace Units
variable (p : Units P c ε η J K)
include p

theorem ready (V : Motion χ) : Guard.Bound (Ready P c ε η J K) := by
  obtain ⟨n,f,h,test⟩ := Synchrony.local_test P p.pos p.low
  obtain ⟨M,u⟩ := spacing (gap K) (div_pos p.pe (zero_lt_one.trans_le p.pk))
  obtain ⟨l,m,g,sl,travel⟩ := Travel.schedule V P
  refine Ribbon.spatial_radius R3 V (a:=steps V (twice (Stations.needed (n+1))))
    (b:=m) (m:=l) (R:=M) (price_slow V (Stations.outer_slow (n+1) h)) sl ?_
  rintro S ⟨B,w,U,v,leaf⟩
  refine ⟨id,w,v.tasks V test u,?_⟩
  rintro I sub Z ⟨D,pos,band⟩ fit
  refine Travel.Range.cover P (S.within I sub) (leaf _ sub D pos band Z fit) travel (O:=Z) ?_
  intro j mj x hx
  exact le_trans (fit _ mj _ hx) (mul_le_mul_of_nonneg_left (band _ mj).2 (by norm_num))

theorem framed (V : Motion χ) : Guard.Bound (Flight.Framed (χ:=χ) (Law K) c J) := by
  refine (p.ready V).partition 2 ?_
  rintro S ⟨l,a,t,U,h,cap⟩
  obtain ⟨Q,w,e⟩ := envelope S
  obtain ⟨B,s⟩ := p.scale h l e
  let z := fun i => decide (Large K S w i)
  refine ⟨Bool,z,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨B,w,U,s.sub sub,?_⟩
  intro I b D pd band Z fit
  refine p.terminal h l e cap (b.trans sub) pd band fit ?_
  intro j mj k mk v
  have eq : z k = z j := (mem_fiber.mp (b mk)).2.trans (mem_fiber.mp (b mj)).2.symm
  exact of_decide_eq_true (eq.trans (decide_eq_true v))

end Units

theorem count (V : Motion χ) (P : Angles χ) (pk : 1 ≤ K) :
    Guard.Bound (χ:=χ) (Law K) := by
  obtain ⟨c,ε,η,J,u⟩ := units P pk
  exact (stable K).reduce V P u.toSetup (u.framed V)

theorem bound (pk : 1 ≤ K) : Guard.Bound (χ:=none) (Law K) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  exact count V P pk

end
end Voronoi.Rising
