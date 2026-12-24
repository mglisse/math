import Voronoi.Exposure.Standard
import Voronoi.Travel.Caps

/-!
# One common length between the diameters and the pressure scales
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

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
variable {p : Polar.Test R3 q} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ : ℕ}
variable {r₁ : ℝ} {a₁ : Annuli b₁ K}

def wide (R : ℝ) (S : Sample R3 χ) := ∃ D, ∀ i ∈ S.M, D ≤ S.d i ∧ S.d i ≤ R*D

theorem wide_count_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (h : 0 < R) : Guard.Bound (χ:=χ) (wide R) (Agreement.Bound j₀) := by
  refine Guard.Bound.from_feasible ((Width.band_cost V P pv pz).bands R 2 (Agreement.Bound.const 1) ?_)
  rintro q S ⟨D,u⟩
  refine ⟨S.d,S.positive_d,?_,fun I sub b => represents b⟩
  intro A
  obtain ⟨i,m⟩ := A.full 0
  obtain ⟨j,l⟩ := A.full 1
  have b := A.gaps (by decide : (0 : Fin 2) < 1) i m j l
  exact False.elim (b.not_ge ((u _ (A.sub _ l)).2.trans
    (mul_le_mul_of_nonneg_left (u _ (A.sub _ m)).1 h.le)))

theorem wide_count (V : Motion χ) (P : Angles χ) (h : 0 < R) : Guard.Bound (χ:=χ) (wide R) := 
  (wide_count_at V P (V.slow _).iterated P.slow.iterated h).classical_rate

def between (K : ℝ) : Paths.Rule where
  ok d h M := ∃ T : ℝ, 0 < T ∧ ∀ i ∈ M, d i ≤ K*T ∧ T*h i ≤ d i^2
  sub f s := by
    obtain ⟨T,p,t⟩ := f
    exact ⟨T,p,fun _ m => t _ (s m)⟩

theorem bound_at (j₀ : ℕ) (pk : 1 ≤ K) : Guard.Bound (χ:=χ) (between K).applies (Agreement.Bound j₀) := by
  obtain ⟨V,pv⟩ := Interleave.motion χ j₀
  obtain ⟨P,pz⟩ := Interleave.angles χ
  let p := P.atQ 0
  let c := min 1 p.δ / 1000
  have v := p.pos
  have pc : 0 < c := by unfold c; positivity
  have small : 1000*c ≤ min 1 p.δ := by unfold c; linarith
  obtain ⟨low,high⟩ := le_min_iff.mp small
  obtain ⟨ε,η,J,g⟩ := Setup.make pc low
  let L := max (1000000*Width.cut p) (64/c)
  have cut : 1000000*Width.cut p ≤ L := le_max_left _ _
  have fee : 64 ≤ L*c := (div_le_iff₀ pc).mp (le_max_right _ _)
  have pl : 0 < L := by linarith only [cut,Width.pos_cut p]
  have kp : 0 < K := by linarith only [pk]
  refine (limited_at V P (pv _) (pz _) g (show 100*c ≤ p.δ by linarith only [high,pc])).split
    (wide_count_at V P (pv _) (pz _) (mul_pos kp pl)) ?_
  rintro S ⟨d,h,q,T,pt,b⟩
  obtain ⟨a,z,e⟩ := Paths.measurements q
  let D := T/L
  have pd : 0 < D := div_pos pt pl
  have eq : L*D = T := mul_div_cancel₀ _ pl.ne'
  let k := fun i => decide (S.d i ≤ D)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases u : k i = true
  · left
    have short (j) (m : j ∈ (S.piece k i).M) : S.d j ≤ D :=
      of_decide_eq_true ((mem_fiber.mp m).2.trans u)
    have time (j) (m : j ∈ S.M) : T ≤ d j^2/h j :=
      (le_div_iff₀ (e _ m).2).mpr (b _ m).2
    refine ⟨T,D,a,_,z.sub sub,pd,(mul_le_mul_of_nonneg_right cut pd.le).trans_eq eq,short,
      ?_,fun _ m => time _ (sub m)⟩
    intro j m
    have r := (mul_le_mul_of_nonneg_right (time _ (sub m)) (z.pa _ (sub m)).le).trans_eq
      (z.size _ (sub m)).symm
    apply le_of_mul_le_mul_left _ pt
    linarith only [r,mul_le_mul_of_nonneg_right fee pd.le,mul_le_mul_of_nonneg_right
      (short _ m) (by norm_num : (0:ℝ) ≤ 64),congrArg (·*c) eq]
  right
  refine ⟨D,?_⟩
  intro j m
  have r : ¬S.d j ≤ D := fun h => u ((mem_fiber.mp m).2.symm.trans (decide_eq_true h))
  change D ≤ S.d j ∧ S.d j ≤ K*L*D
  rw [mul_assoc,eq,← (q _ (sub m)).1]
  exact ⟨(lt_of_not_ge r).le.trans_eq (q _ (sub m)).1.symm,(b _ (sub m)).1⟩

theorem bound (pk : 1 ≤ K) : Guard.Bound (χ:=χ) (between K).applies := 
  (bound_at 1 pk).classical_rate

end
end Voronoi.Travel
