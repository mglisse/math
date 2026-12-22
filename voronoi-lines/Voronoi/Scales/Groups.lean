import Voronoi.Scales.Combined

/-!
# Choosing a direction grid for every mark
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
variable {tag : Keys S n} {axis : Fin n → R3}

open Spatial
open Anchors (grids)

def Grouped (K c τ J : ℝ) (S : Sample R3 χ) :=
  ∃ a t, Full K a ∧ Group S c τ J a t

theorem grouped (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (h : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ τ) (K : ℝ) :
    Guard.Bound (χ:=χ) (Grouped K c τ J) := by
  obtain ⟨n,d⟩ := plan K p l
  obtain ⟨D,pack⟩ := Spatial.packing R3 8
  refine (planned V P p h K n).partition (D*2+1) ?_
  rintro S ⟨a,t,law,m⟩
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  let u := fun x => (S.L x).u
  let A := univ.image u
  have ha (x) : (S.L x).u ∈ A := mem_image_of_mem u (mem_univ _)
  have unit : ∀ x ∈ A, ‖x‖ = 1 := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (S.L i).unit
  obtain ⟨G,cover⟩ := grids pack A
  let g (j : Fin (D*2+1)) : Frame K A := ⟨a,law,G j.val,unit⟩
  have fit (i) (mi : i ∈ S.M) : ∃ j, ∀ x ∈ i, ∀ y ∈ i,
      (g j).axis (t i) (u x) = (g j).axis (t i) (u y) := by
    let T := i.image u
    by_cases b : 0 < width T
    · have sub : T ⊆ A := image_subset_image (subset_univ _)
      obtain ⟨j,r,z⟩ := cover T sub _ b rfl
      have l : width T ≤ 8*a (t i) := by
        refine width_le (mul_pos (by norm_num) (law.pos (m.pos _ mi))).le ?_
        intro x hx y hy
        obtain ⟨x,lx,rfl⟩ := mem_image.mp hx
        obtain ⟨y,ly,rfl⟩ := mem_image.mp hy
        rw [dist_eq_norm]
        exact m.near _ mi _ lx _ ly
      let k : Fin (D*2+1) := ⟨j,r⟩
      have pad : (g k).grid.Padded T (8*(g k).a (t i)) := by
        obtain ⟨v,e,w⟩ := z
        exact ⟨v,e.trans (mul_le_mul_of_nonneg_left l (by norm_num)),w⟩
      exact ⟨k,fun _ x _ y => (g k).padded pad (mem_image_of_mem _ x) (mem_image_of_mem _ y)⟩
    refine ⟨0,?_⟩
    intro x hx y hy
    have e : dist (u x) (u y) ≤ width T :=
      Spatial.dist_le (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rw [dist_le_zero.mp (e.trans (le_of_not_gt b))]
  choose! c fit using fit
  refine ⟨Fin (D*2+1),c,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine d (g (c i)) (S.piece c i) t ⟨m.sub sub,ha,?_⟩
  intro j u₀ x hx y hy
  have e := fit _ (sub u₀) _ hx _ hy
  rw [(mem_fiber.mp u₀).2] at e
  exact e

end
end Voronoi.Scales
