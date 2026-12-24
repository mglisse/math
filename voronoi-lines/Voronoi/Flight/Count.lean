import Voronoi.Flight.Filter

/-!
# Counting contact families with a usable chord at every return
-/

namespace Voronoi.Flight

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
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ h ℓ α β γ : ℝ}

def Admits (K : ℝ) (S : Sample R3 χ) :=
  ∃ T : ℝ, 0 < T ∧ (∀ i ∈ S.M, S.d i ≤ K*T) ∧ Chosen S K T

theorem stable (K : ℝ) : Stable (χ:=χ) (Admits K) := by
  constructor
  · rintro S ⟨T,pt,d,v⟩ I sub
    exact ⟨T,pt,fun _ h => d _ (sub h),v.sub sub⟩
  rintro S ⟨T,pt,d,v⟩ N
  exact ⟨T,pt,d,v.face N⟩

theorem group (p : Paths.Group S c J a t)
    (pk : 1 ≤ K) (tiny : c ≤ 1) (low : K*c ≤ 1) (high : 100000000*K ≤ J)
    (l : 0 < L) (e : T = scale K*L) :
    Ready S K T L a t := by
  have kp : 0 < K := by linarith only [pk]
  refine ⟨p.toMeasurements,pk,l,e,?_,?_,?_⟩
  · intro i m
    linarith only [low,mul_le_mul_of_nonneg_left (p.small _ m) kp.le]
  · intro i m x h j b y u
    exact (p.dir _ m _ h _ b _ u).trans tiny
  intro i m j b u
  exact (mul_le_mul_of_nonneg_right high (S.positive_r _ m).le).trans (p.bands _ m _ b u)

/-- The usual pressure always supplies a window on a thin family. -/
theorem pressure (v : Paths.Group S c J a t) (m : i ∈ S.M) (l : 8 ≤ K) :
    ChosenAt S K (t i) i := by
  intro x h
  obtain ⟨y,e,d⟩ := Travel.distant m x
  refine ⟨y,e,fun j g => ⟨?_,?_,?_⟩⟩
  · exact d.trans (mul_le_mul_of_nonneg_right (by linarith only [l]) (norm_nonneg _))
  · have u := Bundle.gap_le.trans (v.near _ m _ e _ h)
    refine (mul_le_mul_of_nonneg_left u (v.pt _ m).le).trans ?_
    rw [mul_left_comm,← v.size _ m]
    exact mul_le_mul_of_nonneg_right l (S.positive_d _ m).le
  have z : t i*width S i x y ≤ S.d i^2 := by
    refine (mul_le_mul_of_nonneg_left (v.toMeasurements.across m h e) (v.pt _ m).le).trans ?_
    rw [← mul_assoc,← v.size _ m,sq]
  refine (mul_le_mul_of_nonneg_right z (S.positive_r _ m).le).trans ?_
  rw [mul_comm (S.d i^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [g.rise,mul_le_mul_of_nonneg_right l (S.positive_r _ m).le,
    mul_le_mul_of_nonneg_right l (S.positive_r _ g.last).le,
    S.positive_r _ m,S.positive_r _ g.last]

theorem framed (V : Motion) (P : Angles) (pk : 1 ≤ K)
    (p : Setup c ε η J) (low : K*c ≤ 1) (high : 100000000*K ≤ J)
    (tiny : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=none) (Framed (Admits K) c J) := by
  let C := 1000000*Width.cut (P.atQ 0)
  have cp : 0 < C := by unfold C; linarith only [Width.pos_cut (P.atQ 0)]
  have sk : 0 < scale K := by linarith only [scale_one pk]
  have kp : 0 < K := by linarith only [pk]
  refine (Travel.outer V P).split (wide_count V P (show 0 < K*scale K*C by positivity)) ?_
  rintro S ⟨⟨T,pt,d,v⟩,a,t,U,m,z⟩
  let L := T/scale K
  let D := L/C
  have pl : 0 < L := div_pos pt sk
  have pd : 0 < D := div_pos pl cp
  have el : scale K*L = T := mul_div_cancel₀ _ sk.ne'
  have ed : C*D = L := mul_div_cancel₀ _ cp.ne'
  let k := fun i => decide (S.d i ≤ D)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases u : k i = true
  · left
    have r := group m pk p.cap low high pl el.symm
    refine ⟨L,D,U,(r.strides v).sub sub,⟨z.unit,fun _ h => z.near _ (sub h)⟩,pd,ed.le,
      fun _ h => of_decide_eq_true ((mem_fiber.mp h).2.trans u),?_,?_⟩
    · intro j b l e f
      exact (mul_le_mul_of_nonneg_right (by linarith only [p.high] : 4 ≤ J)
        (S.positive_r _ (sub b)).le).trans (m.bands _ (sub b) _ (sub e) f)
    intro j b x g l e y f
    exact (m.cap _ (sub b) _ g _ (sub e) _ f).trans
      (show c ≤ (P.atQ 0).δ/8 by linarith only [p.pos,tiny])
  right
  refine ⟨D,?_⟩
  intro j b
  have q : ¬S.d j ≤ D := fun h => u ((mem_fiber.mp b).2.symm.trans (decide_eq_true h))
  change D ≤ S.d j ∧ S.d j ≤ K*scale K*C*D
  rw [mul_assoc,ed,mul_assoc,el]
  exact ⟨(lt_of_not_ge q).le,d _ (sub b)⟩

theorem bound (pk : 1 ≤ K) : Guard.Bound (χ:=none) (Admits K) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  have kp : 0 < K := by linarith only [pk]
  let c := min (min 1 (P.atQ 0).δ) (1/K) / 1000
  have z := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨b,e⟩ := le_min_iff.mp
    (show 1000*c ≤ min (min 1 (P.atQ 0).δ) (1/K) by unfold c; linarith)
  obtain ⟨tiny,l⟩ := le_min_iff.mp b
  have low : K*c ≤ 1 := (le_div_iff₀' kp).mp (by linarith only [pc,e])
  obtain ⟨ε,η,J,g⟩ := Setup.make pc tiny
  let m := max J (100000000*K)
  have p : Setup c ε η m := {g with band := g.band.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (mul_pos pc pc).le)}
  exact (stable K).reduce V P p (framed V P pk p low (le_max_right ..) (by linarith only [l,pc]))

end
end Voronoi.Flight
