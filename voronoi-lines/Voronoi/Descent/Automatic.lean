import Voronoi.Descent.Pressure

/-!
# The pressure condition implies the return rule
-/

namespace Voronoi.Descent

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
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

theorem Drop.relax (g : Drop S K k i) (h : κ ≤ K) : Drop S κ k i :=
  ⟨g.old,g.new,(mul_le_mul_of_nonneg_right h (S.positive_r _ g.old).le).trans g.rise,
    (mul_le_mul_of_nonneg_right h (S.positive_d _ g.new).le).trans g.fall,g.close⟩

theorem Quiet.enlarge (h : Quiet κ S) (u : κ ≤ K) : Quiet K S := by
  intro k i g x b j m l r d s
  exact h _ _ (g.relax u) _ b _ m l
    ((mul_le_mul_of_nonneg_right u (S.positive_r _ g.new).le).trans r)
    ((mul_le_mul_of_nonneg_right u dist_nonneg).trans d)
    ((mul_le_mul_of_nonneg_right u (le_max_of_le_left dist_nonneg)).trans s)

theorem Params.local_change (p : Params c ε η J K H) (v : Group S c J a t)
    (g : Drop S K k i) (b : x ∈ i) (m : j ∈ S.M) (l : x ∈ j)
    (d : K*dist (S.Q i x) (S.Q j x) ≤ S.d k) : K*change S i j x ≤ S.r i := by
  have pos := zero_lt_one.trans_le p.pk
  rw [change,mul_max_of_nonneg _ _ pos.le]
  apply max_le
  · have u := S.positive_r _ g.old
    refine d.trans ((v.toMeasurements.short g.old).trans (le_trans ?_ g.rise))
    apply mul_le_mul_of_nonneg_right _ u.le
    linarith only [v.small _ g.old,p.cap,p.pk]
  rw [dist_eq_norm,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (v.cap _ g.new _ b _ m _ l) pos.le).trans p.smallK)
    (S.positive_r _ g.new).le).trans_eq (mul_one _)

theorem automatic (p : Params c ε η J K H) (v : Group S c J a t) (h : Quiet K S)
    (pk : 10000000000000000 ≤ K) : Rule K S := by
  intro k i g x b
  have tiny : 8*c ≤ 1 := by
    linarith only [p.smallK,mul_le_mul_of_nonneg_right pk p.pos.le,p.pos]
  have z : Flight.Ready S 8 (t i) (t i/8192) a t :=
    Flight.group v (by norm_num) p.cap tiny (by linarith only [pk,p.bands])
      (div_pos (v.pt _ g.new) (by norm_num)) (by unfold Flight.scale; ring)
  obtain ⟨o,w⟩ := z.run (Flight.pressure v g.new le_rfl) b
  exact ⟨o,fun _ m l r d => w _ (visit v h g b m l r d (p.local_change v g b m l d) pk)⟩

theorem quiet (V : Motion χ) (P : Angles χ) (κ : ℝ) : Guard.Bound (χ:=χ) (Quiet κ) := by
  let K := max 10000000000000000 κ
  have pk : 10000000000000000 ≤ K := le_max_left ..
  obtain ⟨c,ε,η,J,H,p⟩ := params (show 1 ≤ K by linarith only [pk])
  exact count V P (stable κ) p (fun {_} h {_ _} v => automatic p v (h.enlarge (le_max_right ..)) pk)

theorem bound (K : ℝ) : Guard.Bound (χ:=none) (Quiet K) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  exact quiet V P K

end
end Voronoi.Descent
