import Voronoi.Chords.Pack

/-!
# A common scale from local comparisons on copies
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {w₀ : S.label → S.label → ℝ}

def Comparable (F : S.label → S.label → Prop) (name : S.label → S.label → β)
    (w₀ : S.label → S.label → ℝ) (K : ℝ) :=
  ∀ ⦃x y u v⦄, F x y → F u v → Common (S:=S) name x y u v → w₀ x y ≤ K*w₀ u v

def Band (F : S.label → S.label → Prop) (w₀ : S.label → S.label → ℝ) (H : ℝ) :=
  ∀ ⦃x y⦄, F x y → w₀ x y ≤ H ∧ H ≤ 2*w₀ x y

theorem top (ne : ∃ x y, F x y) (w₀ : S.label → S.label → ℝ) :
    ∃ x y, F x y ∧ ∀ ⦃u v⦄, F u v → w₀ u v ≤ w₀ x y := by
  obtain ⟨x,y,h⟩ := ne
  have f : (univ : Finset (Edges S F)).Nonempty := ⟨⟨(x,y),h⟩,mem_univ _⟩
  obtain ⟨e,_,high⟩ := exists_max_image _ (fun e : Edges S F => w₀ e.val.1 e.val.2) f
  exact ⟨_,_,e.property,fun a b g => high ⟨(a,b),g⟩ (mem_univ _)⟩

theorem bands (p : 0 < K) (pack : Spatial.Packing ℝ (Real.log K / Real.log 2 + 1) n)
    (pos : ∀ ⦃x y⦄, F x y → 0 < w₀ x y)
    (comp : Comparable (S:=S) F name w₀ K)
    (pay : ∀ G, (∀ ⦃x y⦄, G x y → F x y) → ∀ ⦃u v⦄, G u v →
      Band (S:=S) G w₀ (w₀ u v) → Price π₀ name G q) :
    Price π₀ name F (q*(2*(n*2))) := by
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine boxes (z₀:=fun x y => Real.log (w₀ x y)) l pack ?_ ?_
  · intro x y u v f g h
    rw [div_mul_cancel₀ _ l.ne',Real.dist_eq]
    have a := Real.log_le_log (pos f) (comp f g h)
    have b := Real.log_le_log (pos g) (comp g f h.symm)
    rw [Real.log_mul p.ne' (pos g).ne'] at a
    rw [Real.log_mul p.ne' (pos f).ne'] at b
    exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩
  intro G sub ne together
  obtain ⟨x,y,h,t⟩ := top (S:=S) ne w₀
  refine pay G sub h ?_
  intro u v m
  refine ⟨t m,(Real.log_le_log_iff (pos (sub h)) (mul_pos (by norm_num) (pos (sub m)))).mp ?_⟩
  have r := together h m
  rw [Real.dist_eq] at r
  rw [Real.log_mul (by norm_num) (pos (sub m)).ne']
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) r)

end
end Voronoi.Chords
