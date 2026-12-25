import Voronoi.Sectors.Sight

/-!
# Angular intervals with room at both ends
-/

namespace Voronoi.Sectors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Polar Facing
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ} {p : Parameters R3 q} {l₁ l₂ : ℝ}

theorem margins (g : WideGap c (4*p.G) K) (pc : 0 < c) (d : Annuli n K)
    {t : Fin m₀ ↪o Fin n} {J : Fin m₀ → Edges S F → Finset S.label}
    (f₀ : Edges S F)
    (bounds : ∀ i e, Witness S f.N (p.δ/2) (J i e) e.val.1 e.val.2 ∧
      d.lo (t i) ≤ 20*β S f.N (J i e) ∧ c*β S f.N (J i e) ≤ 8*d.hi (t i)) :
    Intervals p (fun i => d.lo (t i)/40) (fun i => 16*d.hi (t i)/c) ∧
    ∀ i e, β S f.N (J i e) ∈ Set.Ioo (d.lo (t i)/40) (16*d.hi (t i)/c) := by
  have within (i) (e) : β S f.N (J i e) ∈ Set.Ioo (d.lo (t i)/40) (16*d.hi (t i)/c) := by
    obtain ⟨hit,a,b⟩ := bounds i e
    refine ⟨by linarith only [a,d.lo_pos (t i)],(lt_div_iff₀ pc).mpr ?_⟩
    linarith only [b,d.lo_pos (t i),d.valid (t i)]
  refine ⟨⟨fun i => div_pos (d.lo_pos _) (by norm_num),
    fun i => (within i f₀).1.le.trans (within i f₀).2.le,?_,?_⟩,within⟩
  · intro i
    exact (within i f₀).1.le.trans ((bounds i f₀).1.cap.trans (half_le_self p.pos.le))
  intro i j lt
  rw [← mul_div_assoc,div_le_iff₀ pc]
  linarith only [mul_le_mul_of_nonneg_right g.gap
    ((d.lo_pos (t i)).trans_le (d.valid (t i))).le,mul_le_mul_of_nonneg_left
    (d.gaps (t.strictMono lt)) pc.le]

end
end Voronoi.Sectors
