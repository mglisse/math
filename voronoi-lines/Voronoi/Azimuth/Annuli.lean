import Voronoi.Azimuth.Grid

/-!
# A bounded cover for repetitions through the normal order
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

namespace Grid
variable (v : Grid p S D N₁) (h : Gap p M R) (u : Annuli (n+2) R)
include v h

theorem pick (pos : 0 ≤ M) (cut : B ≤ M*D) (mj : j ∈ S.M)
    (e : u.record (occurrences S.M) N₁ j x y) (k : Fin n) :
    Pick S p (N₁ j) (u.core+D) (u.lo (Fin.last (n+1))/2) B
      (u.lo k.succ.castSucc/16) (8*u.hi k.succ.castSucc) x y := by
  obtain ⟨o,g,z⟩ := e.1
  obtain ⟨i,a,t⟩ := e.2 k.succ.castSucc
  have b : S.Hit o x y := Sample.hit g
  have c : S.Hit i x y := Sample.hit a
  have f := v.first u mj e
  have lt : 0 < k.succ.castSucc := by simp
  obtain ⟨l,r⟩ := v.turn h u c.mem c.left f lt t
  obtain ⟨_,small,d⟩ := h.large u f lt
  have cap := v.cap _ c.mem _ c.left _ mj
  refine ⟨i,o,c,b,v.center u b.mem b.left z,v.center u b.mem b.right z,
    (half_pos (u.lo_pos _)).trans_le l,cap,
    (h.trigger u f pos cut lt).trans l,small.trans l,
    (mul_le_mul_of_nonneg_left r (by norm_num)).trans (h.reserve u (Fin.castSucc_lt_last _)),
    ?_,by linarith only [l],by linarith only [r]⟩
  have low : D ≤ p.ε*(dist (normal S i x) (N₁ j)/4) :=
    by linarith only [d,mul_le_mul_of_nonneg_left l p.pos.le]
  exact (v.short _ c.mem).trans
    ((mul_le_mul_of_nonneg_left low (S.positive_r _ c.mem).le).trans_eq (by ring))

theorem tally (A₀ : Test p) (cond : A₀.property S B) (pos : 0 ≤ M) (cut : B ≤ M*D)
    : ∃ (ι : Type) (z : S.label → S.label → ι) (t : Finset S.label → S.label → ι),
        Registers.Coherent S z t ∧
        ∀ j ∈ S.M, ∀ w : Annuli (A₀.steps+2) R, ∀ E : Finset (S.label × S.label),
          (∀ e ∈ E, w.record (occurrences S.M) N₁ j e.1 e.2) →
          Registers.Rate z E (A₀.fee (levels S.n)) := by
  obtain ⟨ι,z,t,c,g⟩ := A₀.run cond
  refine ⟨ι,z,t,c,?_⟩
  intro j mj w
  exact g (F:=w.record (occurrences S.M) N₁ j) (v.unit _ mj) (h.angles w)
    (fun _ _ => v.live h w mj) (fun _ _ => v.pick h w pos cut mj)

end Grid

end
end Voronoi.Azimuth
