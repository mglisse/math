import Voronoi.Returns.Separation

/-!
# A partition of the winners visible from a single contact
-/

namespace Voronoi.Returns

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

variable {α : Type} {A₀ : Finset α} {x₀ y₀ : α} {f₀ : α → ℝ}

theorem gap (size : A₀.card ≤ 4) (m₀ : x₀ ∈ A₀) (m₁ : y₀ ∈ A₀)
    (lo : f₀ x₀ = 0) (hi : H ≤ f₀ y₀) (ph : 0 < H) :
    ∃ c : ℝ, 0 ≤ c ∧ c+H/3 ≤ H ∧ ∀ x ∈ A₀, f₀ x ≤ c ∨ c+H/3 ≤ f₀ x := by
  by_contra! deny
  have b (j : Fin 3) : (j.val:ℝ)*H/3+H/3 ≤ H := by
    have l : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
    linarith only [mul_le_mul_of_nonneg_right l ph.le]
  choose z mz l u using fun j : Fin 3 => deny _ (by positivity) (b j)
  have both (j : Fin 3) : z j ∈ (A₀.erase x₀).erase y₀ := by
    have low : 0 < f₀ (z j) := lt_of_le_of_lt (by positivity) (l j)
    have high := (u j).trans_le ((b j).trans hi)
    exact mem_erase.mpr ⟨ne_of_apply_ne f₀ high.ne,mem_erase.mpr
      ⟨ne_of_apply_ne f₀ (lo.trans_lt low).ne',mz j⟩⟩
  have strict : StrictMono (f₀ ∘ z) := by
    intro j k lt
    have e : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val by omega)
    exact (u j).trans_le (le_trans (by linarith only [mul_le_mul_of_nonneg_right e ph.le]) (l k).le)
  have many : (univ : Finset (Fin 3)).card ≤ ((A₀.erase x₀).erase y₀).card :=
    card_le_card_of_injOn z (fun j _ => both j)
      (Function.Injective.injOn (Function.Injective.of_comp strict.injective))
  have ne : y₀ ≠ x₀ := ne_of_apply_ne f₀ (by linarith only [lo,hi,ph])
  rw [card_univ,Fintype.card_fin,card_erase_of_mem (mem_erase.mpr ⟨ne,m₁⟩),
    card_erase_of_mem m₀] at many
  omega

/-- All winners on opposite sides have distances to one contact
differing by a third of the width or more. -/
structure Cut (S : Sample R3 χ) (a : Finset S.label → ℝ) (i : Finset S.label)
    (z : S.label) (A : Finset S.label) : Prop where
  mem : z ∈ A
  sub : A ⊆ i
  high : (i \ A).Nonempty
  split : ∀ x ∈ A, ∀ y ∈ i \ A,
    ‖(S.L x).residual (S.Q i z)‖ + (a i*S.d i)/3 ≤ ‖(S.L y).residual (S.Q i z)‖

theorem cut (p : Measurements S a t) (mi : i ∈ S.M) : ∃ z A, Cut S a i z A := by
  obtain ⟨y,my,z,mz,q⟩ := (p.band _ mi).1
  let f₀ := fun x => ‖(S.L x).residual (S.Q i z)‖
  rw [one_mul] at q
  have lo : f₀ z = 0 := by
    unfold f₀
    rw [← Bundle.residual (S.L z) (S.X i)]
    change ‖Height.h (S.L z).u (S.Q i z-S.Q i z)‖ = 0
    rw [sub_self,map_zero,norm_zero]
  have hi : a i*S.d i ≤ f₀ y := q
  have ph := mul_pos (p.pa _ mi) (S.positive_d _ mi)
  obtain ⟨c,l,h,b⟩ := gap (S.cap _ mi) mz my lo hi ph
  let A := i.filter fun x => f₀ x ≤ c
  have n : y ∉ A := fun m => by linarith only [h,hi,ph,(mem_filter.mp m).2]
  refine ⟨z,A,mem_filter.mpr ⟨mz,lo.trans_le l⟩,filter_subset _ _,⟨y,mem_sdiff.mpr ⟨my,n⟩⟩,?_⟩
  intro x mx v mv
  obtain ⟨u,n⟩ := mem_sdiff.mp mv
  exact (add_le_add_left (mem_filter.mp mx).2 _).trans
    ((b v u).resolve_left fun s => n (mem_filter.mpr ⟨u,s⟩))

end
end Voronoi.Returns
