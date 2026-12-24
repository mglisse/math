import Voronoi.Axial.Origin

/-!
# Pair witnesses in a viewing interval with no given origin
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f g : Frame R3} {i j k l a b c d : Site R3}
variable {O P Q u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {W : Finset (Site R3)}

/-- Only the angular scale is restricted by a step. -/
structure Observation where
  X : R3
  Q : R3
  r : ℝ
  t : ℝ

structure Match (W : Finset (Site R3)) (f : Frame R3) (a b c d : Site R3)
    (δ L U : ℝ) (P : Observation) : Prop where
  ray : Ray f P.X P.Q P.r P.t
  start : 16*L ≤ P.t
  stop : 8*P.t ≤ U
  tie : b.score P.X = a.score P.X
  lc : c.score P.X < a.score P.X
  ld : d.score P.X < a.score P.X
  near : Near W P.Q (δ*P.r*P.t)

theorem score_sub (i j : Site R3) (O X : R3) :
    (i.inUnits O 1).score (X-O) - (j.inUnits O 1).score (X-O) = i.score X - j.score X := by
  simpa only [Site.moved,inv_one,one_smul,one_pow,div_one] using i.inUnits_gap j O 1 X

theorem Match.hit {P : Observation} (h : Match W f a b c d δ L U P)
    (ma : a ∈ W) (mb : b ∈ W) (mc : c ∈ W) (_md : d ∈ W)
    (B : Bundle W g η) (cap : η ≤ 2*δ)
    (mov : Tilt f g (4*L) δ) (base : Near W O (δ*P.r*P.t)) :
    ∃ t ∈ Icc L U, ∃ r x,
      Hit g (a.inUnits O 1) (b.inUnits O 1) (c.inUnits O 1) (d.inUnits O 1) η (1000*δ) t r x := by
  have seen : Seen W f g O P.X P.Q (4*L) η δ P.r P.t :=
    ⟨B,cap,mov,h.ray,by linarith only [mov.pos,h.start],base,h.near⟩
  obtain ⟨r,t,x,e,pr,ht,w,p⟩ := seen.coords
  refine ⟨t,⟨by linarith only [ht.1,h.start],ht.2.trans h.stop⟩,r,x,
    ⟨pr,w,p _ ma,p _ mb,p _ mc,?_,?_,?_⟩⟩
  · rw [Angular.slice,Angular.slice,← e,← sub_eq_zero,score_sub,sub_eq_zero]
    exact h.tie
  · rw [Angular.slice,Angular.slice,← e,← sub_pos,score_sub,sub_pos]
    exact h.lc
  · rw [Angular.slice,Angular.slice,← e,← sub_pos,score_sub,sub_pos]
    exact h.ld

theorem choose_origin {A : Type} [Fintype A] [Nonempty A] {P : A → Observation}
    (near : ∀ k, Near W (P k).Q (δ*(P k).r*(P k).t)) :
    ∃ O, ∀ k, Near W O (δ*(P k).r*(P k).t) := by
  obtain ⟨j,_,le⟩ := Finset.exists_min_image Finset.univ
    (fun k => δ*(P k).r*(P k).t) Finset.univ_nonempty
  exact ⟨(P j).Q, fun k => (near j).mono (le k (Finset.mem_univ _))⟩

end
end Voronoi.Axial
