import Voronoi.FixedWidth.Count
import Voronoi.Paths.Powers

/-!
# Leaving a gap proportional to the maximum path length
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

theorem Range.sub (p : Range S a H) (h : I ⊆ S.M) :
    Range (S.within I h) a H := fun _ m => p _ (h m)

def Narrow (c J : ℝ) (S : Sample R3 χ) := ∃ H a t, Group S c J a t ∧ 0 < H ∧ Range S a H

theorem narrow (V : Motion χ) (P : Angles χ) (h : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (c₀ : 128000000*c ≤ 1) : Guard.Bound (χ:=χ) (Narrow c J) := by
  let C := 10000000000000000*J*1000000/η
  obtain ⟨k,l⟩ := plenty h.ph C
  refine (ready V P h g).layers (shades_small k) ?_
  rintro S ⟨H,a,t,p,v,u⟩
  obtain ⟨r,q⟩ := ranks (le_refl (2:ℝ)) S.positive_d
  let m := Nat.log 2 (levels S.n)+k
  let z := fun i => r i % (m+2)
  letI : DecidableEq ℕ := fun _ _ => Classical.propDecidable _
  refine ⟨ℕ,z,(card_le_card ?_).trans (card_range (m+2)).le,?_⟩
  · intro b x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  intro x _
  let I := S.piece z x
  have e (i) (v : i ∈ I.M) := mem_fiber.mp (show i ∈ (S.piece z x).M from v)
  have sub : I.M ⊆ S.M := fun _ j => (e _ j).1
  have pn := levels_pos S.n
  have b := budget h.ph pn
  refine ⟨H,a,t,p.sub sub,h,c₀,v,u.sub sub,b.1,b.2,?_⟩
  intro i mi j mj cmp
  have co : r i % (m+2) = r j % (m+2) := (e _ mi).2.trans (e _ mj).2.symm
  have gap := q.colored (sub mi) (sub mj) cmp co
    (w:=S.d) (fun _ _ _ _ d => d) (by norm_num)
  have up := scale_up h.ph pn (l _ pn) (S.positive_d _ (sub mi)) gap
  unfold C at up
  rw [div_mul_eq_mul_div,div_le_iff₀ h.ph] at up
  change 10000000000000000*J*S.d i ≤ η*(fraction (unitCost η (levels S.n))*S.d j)
  unfold fraction
  linarith only [up]

end
end Voronoi.FixedWidth
