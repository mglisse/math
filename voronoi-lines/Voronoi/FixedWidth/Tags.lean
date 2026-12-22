import Voronoi.FixedWidth.Colors

/-!
# One color for the direction and the transverse errors
-/

namespace Voronoi.FixedWidth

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

def Tagging (c ε J : ℝ) (n : ℕ) :=
  ∀ (S : Sample R3 χ) (H : ℝ) (w : Finset S.label → ℝ), 0 < H →
    (∀ i ∈ S.M, ∀ u ∈ i, ∀ x ∈ i, ‖(S.L u).residual (S.Q i x)‖ ≤ 2*H) →
    (∀ i ∈ S.M, ∀ x ∈ i, ∃ V, ‖V‖ = 1 ∧ Faces S c ε J H (w i) i x V) →
    ∃ (tag : Keys S n) (axis : Fin n → R3), (∀ k, ‖axis k‖ = 1) ∧
      ∀ i ∈ S.M, ∀ x ∈ i,
        Direct S c ε J (pressure H ∘ w) w tag i x (axis (tag i x))

theorem tagging (p : Setup c ε η J) : ∃ n, Tagging (χ:=χ) c ε J n := by
  obtain ⟨m,z,v,f⟩ := compass p.pos
  obtain ⟨n,g⟩ := colors p.pe
  let dir := fun k => if ‖v k‖ = 1 then v k else EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have unit (k) : ‖dir k‖ = 1 := by
    unfold dir
    split
    · assumption
    simp
  let enc := Fintype.equivFin (Fin m × Fin n)
  refine ⟨Fintype.card (Fin m × Fin n),?_⟩
  intro S H w ph width faces
  obtain ⟨b,close⟩ := g S H ph width
  choose! U un ht using faces
  let tag := fun i x => enc (z (U i x),b i x)
  let axis := fun k => dir (enc.symm k).1
  refine ⟨tag,axis,fun _ => unit _,?_⟩
  intro i mi x hx j mj y hy u hu hv eq near test
  obtain ⟨d,l⟩ := f _ (un _ mi _ hx)
  have e : ‖U i x-axis (tag i x)‖ ≤ c := by
    simpa only [tag,axis,Equiv.symm_apply_apply,dir,if_pos d] using l
  have a := close _ mi _ hx _ mj _ hy _ hu hv (congrArg Prod.snd (enc.injective eq))
  obtain ⟨r,s⟩ := ht _ mi _ hx _ mj _ hy _ hu near a test
  exact ⟨r,round p e s⟩

end
end Voronoi.FixedWidth
