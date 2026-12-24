import Voronoi.Receipts.Cover

/-!
# Charging projected sets with exact winners
-/

namespace Voronoi.Receipts

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Subsets
variable {β : Type}

theorem exact_count {P : Test β} (b : Guard.Bound (χ:=none) (Valid P) (Rate μ 2)) :
    ∃ u, Rate μ 2 u ∧ ExactCount P u := by
  obtain ⟨f,p,t⟩ := b
  obtain ⟨g,s,v⟩ := cover ((Rate.const 256).mul p)
  refine ⟨g,s,?_⟩
  intro α _ _ pos n sm L sk k pk cap c A h
  let Q := fun i X (_ : ℝ) => P c L i X
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,w⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,m⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    exact ⟨l,X,r,z,m,w⟩
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,pos,L,sk,k,pk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  have size := (t S ⟨c,w⟩).trans (Nat.mul_le_mul_right _ u)
  have l : levels S.n ≤ levels n :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_left sm _)) _
  have fee := v l
  exact many.trans ((Nat.mul_le_mul_left 256 size).trans
    (le_trans (le_of_eq (show 256*((support A).card*f (levels S.n)) =
      (support A).card*(256*f (levels S.n)) by ring)) (Nat.mul_le_mul_left _ fee)))

end
end Voronoi.Receipts
