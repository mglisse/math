import Voronoi.Ribbon.Limit

/-!
# One inner order valid after any homogeneous restriction
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C H K M R T ρ κ : ℝ}
variable {n q D l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

def Ready (P : Angles χ) (c ε b : ℝ) (S : Sample R3 χ) := ∃ N Z θ h z,
  Sites P S N Z c ε b θ h z ∧ ∃ (L : Finset (R3 × ℝ)) (𝒢 : Anchors.Grid L),
    (∀ i ∈ S.M, place S z i ∈ L) ∧ GuardGrid.Padded 𝒢 S.M (place S z) S.d

def Schedule (S : Sample R3 χ) (m d : ℕ) :=
  ∃ r : Finset S.label → ℕ,
    (∀ i ∈ S.M, ∀ j ∈ S.M, r i = r j → Guard.band S i = Guard.band S j) ∧
    Timeline.Limit univ (Timeline.contract r (occurrences S.M)) m d

theorem ready (p : Setup P c ε b) (V : Motion χ) :
    ∃ (m : ℕ) (f : ℕ → ℕ), Slow f ∧ ∀ (S : Sample R3 χ), Ready P c ε b S → Schedule S m (f (levels S.n)) := by
  obtain ⟨R,n,f,d,pos,huge,t⟩ := diameter_test V P p
  let b₀ := 2*(V.need+n)+1
  let T := max 400 (100*R/(ε/100))+1
  have high : 400 < T := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have gap : 100*R < T*(ε/100) := (div_lt_iff₀ (div_pos p.pe (by norm_num))).mp
    (lt_add_of_le_of_pos (le_max_right _ _) one_pos)
  obtain ⟨D,a⟩ := Spatial.packing (R3 × ℝ) ((2+2/(ε/100))*512/(ε/100))
  obtain ⟨k,s⟩ := Spatial.packing (R3 × ℝ) (64*T+2)
  refine ⟨Anchors.amount (D*2+1) k (b₀+1),_,Guard.slow V b₀ d,?_⟩
  rintro S ⟨N,Z,θ,h,z,ok,L,F,e,g⟩
  obtain ⟨u,j⟩ := join_sites ok e g
  obtain ⟨r,m⟩ := Anchors.order F
  refine ⟨r ∘ place S z ∘ u,fun _ l _ n => Guard.code j m l n,?_⟩
  exact limit V ok j m (t _) huge pos high gap (Nat.lt_succ_self _) a s

def Inside (P : Angles χ) (c ε b : ℝ) (S : Sample R3 χ) :=
  ∃ N Z θ h, Body P S N Z c ε b θ h

def Cover (Q : Sample R3 χ → Prop) (m : ℕ) (S : Sample R3 χ) :=
  ∃ f : Finset S.label → ℕ, (∀ i ∈ S.M, f i < m) ∧
    ∀ I (u : I ⊆ S.M), I.Nonempty → (∀ i ∈ I, ∀ j ∈ I, f i = f j) → Q (S.within I u)

theorem bounded_colors {α : Type} [Fintype α] {Q : Sample R3 χ → Prop} (d : Finset S.label → α)
    (ok : ∀ I (u : I ⊆ S.M), I.Nonempty →
      (∀ i ∈ I, ∀ j ∈ I, d i = d j) → Q (S.within I u)) : Cover Q (Fintype.card α) S := by
  obtain ⟨z,g,e⟩ := number (M:=S.M) (f:=d) (card_le_univ _)
  exact ⟨z,g,fun I u ne a => ok I u ne (fun i m j n => e j (u n) i (u m) (a _ m _ n))⟩

end
end Voronoi.Ribbon

