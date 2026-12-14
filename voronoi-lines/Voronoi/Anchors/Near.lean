import Voronoi.Anchors.Flat

/-!
# The near-axis test
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B α θ κ : ℝ} {M' O : R3} {a : Finset S.label → ℝ}

theorem Pass.positive {P : R3 → Sample R3 χ → Prop}
    (test : Pass (fun N S => P N S ∧ Positive N S)) : Pass P := by
  obtain ⟨K,b,f,slow,t⟩ := test
  exact ⟨K,b,f,slow,fun q S N w p => t q S N ⟨w,p⟩ p⟩

theorem near (V : Motion χ) (P : Angles χ)
    (ht : 2*201 ≤ H) (cap : 2*201 ≤ (P.atQ 0).δ*H)
    (low : c ≤ 1/100) (tiny : 100*20100*ε ≤ 1)
    (single : Pass (χ:=χ) (fun N S => Narrow c ε H N S ∧ OneBand S.M (S.Z N))) :
    Pass (χ:=χ) (Narrow c ε H) := by
  obtain ⟨B,n,f,slow,sep⟩ := height_test V P le_rfl ht cap low tiny
  obtain ⟨K,b,g,sg,t⟩ := single
  refine Pass.positive (Pass.ordered true B 2 1 K n b slow sg ?_)
  rintro N S ⟨w,p⟩
  refine ⟨S.Z N,fun _ h => w.axis.alt h,?_,
    fun q => sep q S N w.sm w.axis w.close (w.tiny.some le_rfl),?_⟩
  · intro i hi j hj gap
    rw [one_mul] at gap
    exact w.tiny.weak_height (by linarith only [tiny]) w.axis w.close low hi hj gap
  · intro q U h z
    exact t q _ N ⟨w.sub h,z⟩ (p.sub h)

theorem central (V : Motion χ) (P : Angles χ) (test : Horizontal χ α θ)
    (pa : 0 < α) (cut : α ≤ 1/100) (cap : θ ≤ 1)
    (pc : 0 < c) (low : c ≤ 1/10000) (cost : 64*c ≤ α) (tiny : ε ≤ c)
    (price : 100*20100*ε ≤ 1)
    (ht : 2*201 ≤ H) (ch : 4 ≤ θ*H) (bound : 2*201 ≤ (P.atQ 0).δ*H) :
    Pass (χ:=χ) (fun N S => Scene (P.atQ 0).δ ε H N S ∧ CloseAxis S N c) := by
  refine (near V P ht bound (by linarith only [low] : c ≤ 1/100) price
    (flat test pa cut cap pc low cost tiny ht ch)).mono ?_
  rintro N S ⟨d,a⟩
  exact ⟨d.diam,d.axis pc.le (by linarith only [low]) a,a,d.mark⟩

end
end Voronoi.Anchors
