import Voronoi.Scales.Loans

/-!
# Separation of repeated observations at a fixed line
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}

structure Separation (S : Sample R3 χ) (η J : ℝ) (a : ℝ → ℝ)
    (w : Finset S.label → ℝ) (tag : Keys S n) : Prop where
  apart : ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S i = Guard.band S j →
    Jump η (w i) (w j) → ∀ x ∈ i, x ∈ j → tag i x = tag j x →
      J * diam a (w i) ≤ ‖S.Q i x-S.Q j x‖ ∨
      J*w i ≤ S.r i*‖normal S i x-normal S j x‖

structure Loans (S : Sample R3 χ) (η J : ℝ) (a : ℝ → ℝ)
    (t w : Finset S.label → ℝ) (tag : Keys S n) : Prop extends Separation S η J a w tag where
  cover : ∀ i ∈ S.M, t i ≤ w i ∧ ∃ j, Loan S η (a (w i)) (diam a (w i)) i j

theorem loans (K : ℝ) (p : Setup c ε η J) :
    ∃ n, ∀ {A₀ : Finset R3} (g : Frame K A₀) (S : Sample R3 χ) (t : Finset S.label → ℝ)
      (τ : ℝ), Prepared S c τ J g t → ∃ w, ∃ tag : Keys S n, Loans S η J g.a t w tag := by
  obtain ⟨k,co⟩ := Point.packing K (by norm_num : (0:ℝ) < 8)
  let L := 16*(2*J)/meshSize η
  have pm : 0 < meshSize η := by unfold meshSize; linarith only [p.ph]
  have jp := p.jp
  have lp : 0 ≤ L := by unfold L; positivity
  obtain ⟨d,more⟩ := Point.packing K (by positivity : 0 < L+6)
  have u : 16*(2*J) ≤ L*meshSize η := (div_le_iff₀ pm).mp le_rfl
  let e := Fintype.equivFin (Hue k d)
  refine ⟨Fintype.card (Hue k d),?_⟩
  intro A₀ g S t τ h
  have m : meshSize η ≤ 1 := by unfold meshSize; linarith only [p.hc]
  obtain ⟨r,col,v,z⟩ := reserve_bands_le (co g) (more g) pm m lp u h.cloud
    (Prepared.nominal t) S.M (Guard.band S) (fun _ m => h.nonempty m)
    (fun _ m => mul_pos (by norm_num) (h.pos _ m))
    (fun _ m => ⟨h.width_pos m,h.width_le p.cap m⟩)
  refine ⟨t ∘ r,fun i x => e (col i (h.datum i x)),⟨?_⟩,?_⟩
  · intro i mi j mj b high x hx hy eq
    change 2048*t (r i) < meshSize η*t (r j) at high
    have dd := z _ mi _ mj b (by unfold Prepared.nominal; linarith only [high])
      (h.datum i x) (mem_image_of_mem _ hx) (h.datum j x)
      (mem_image_of_mem _ hy) (e.injective eq)
    unfold Prepared.nominal at dd
    by_contra! deny
    have pt := h.pos _ (v _ mi).1
    have r := h.on_line mi b x pt (show 1 ≤ J by linarith only [p.high]) deny.1.le deny.2.le
    linarith only [dd,r,mul_pos jp pt]
  intro i mi
  obtain ⟨l,b,a⟩ := v i mi
  obtain ⟨x,y⟩ := h.of_uses p mi l b a
  exact ⟨x,r i,y⟩

end
end Voronoi.Scales
