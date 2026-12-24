import Voronoi.Azimuth.Window
import Voronoi.Azimuth.Annuli
import Voronoi.Travel.Schedule

/-!
# An order of unit normals at one fixed angular resolution
-/

namespace Voronoi.Azimuth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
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

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

theorem spacing (N₁ : Finset S.label → R3) (pos : 0 < D) :
    Grouping.Spacing S.M N₁ (fun _ => D/4) (fun _ => D/4) := by
  refine ⟨fun _ _ => by positivity,fun _ _ => le_rfl,fun _ _ _ _ =>
    le_add_of_nonneg_right dist_nonneg,?_⟩
  intro i _ j _ l _
  linarith only [pos,l]

theorem Window.grid (v : Window S D c η J U a t) (u : Setup c ε η J)
    (tiny : 4*c ≤ p.ε)
    (h : Marks S N₁) (gr : Grouping.Class S.M N₁ (fun _ => D/4) g) :
    Grid p S D (N₁ ∘ g) := by
  refine ⟨v.pos,fun _ m => (v.short _ m).trans
    (mul_le_of_le_one_left (mul_pos (S.positive_r _ m) v.pos).le u.hc),
    fun _ m => h.unit _ (gr.mem _ m),?_,?_,?_⟩
  · intro i mi x hx j mj
    obtain ⟨y,hy,e⟩ := h.head _ (gr.mem _ mj)
    rw [Function.comp_apply,e,dist_eq_norm]
    linarith only [v.group.cap _ mi _ hx _ (gr.mem _ mj) _ hy,tiny]
  · intro i mi x hx
    have d : dist (normal S i x) (N₁ i) ≤ D/2 := by
      obtain ⟨y,hy,e⟩ := h.head _ mi
      rw [e,dist_eq_norm]
      apply le_of_mul_le_mul_left _ (S.positive_r _ mi)
      rw [same_station mi]
      refine (Aspect.span mi hx hy).trans ((v.short _ mi).trans ?_)
      have r := mul_pos (S.positive_r _ mi) v.pos
      have l : η ≤ 1/2 := by linarith only [u.mesh,u.ec,u.cap]
      linarith only [mul_le_mul_of_nonneg_right l r.le]
    rw [Function.comp_apply]
    linarith only [d,gr.close _ mi,dist_triangle (normal S i x) (N₁ i) (N₁ (g i))]
  intro i mi j mj l
  have ne : g i ≠ g j := fun e => l.ne' (by simp [e])
  rw [Function.comp_apply,Function.comp_apply]
  linarith only [(gr.apart _ mi _ mj rfl ne).1,v.pos]

theorem Grid.small (v : Grid p S D N₁) (sub : I ⊆ S.M)
    (same : ∀ i ∈ I, ∀ j ∈ I, N₁ i = N₁ j) :
    Common (S.within I sub) (2*D) := by
  intro i mi x hx j mj y hy
  have a := v.near _ (sub mi) _ hx
  rw [same _ mi _ mj] at a
  change ‖normal S i x-normal S j y‖ ≤ _
  rw [← dist_eq_norm]
  linarith only [a,v.near _ (sub mj) _ hy,dist_triangle_right (normal S i x) (normal S j y) (N₁ j)]

end
end Voronoi.Azimuth
