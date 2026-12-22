import Voronoi.Ribbon.Plan

/-!
# A fixed number of classes supplies the entire spatial construction
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C H K M R T ρ κ : ℝ}
variable {n q D l₀ n₀ k₀ b₀ : ℕ} {P : Angles}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

open ContactOrder

theorem partition (p : Setup P c ε b) :
    ∃ m, ∀ S, Inside P c ε b S → Cover (Ready P c ε b) m S := by
  obtain ⟨D,s⟩ := Spatial.packing (R3 × ℝ) 8
  obtain ⟨q,f,l⟩ := Exponent.mesh R3 1 (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨r,high⟩ := pow_unbounded_of_one_lt (4*jump b) (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,cut⟩ := tags (by have := p.pc; positivity : 0 < c/100)
  let α := Fin (D*2+1) × Fin q × Fin (r+1) × Fin m × Fin m
  refine ⟨Fintype.card α,?_⟩
  rintro S ⟨N,Z,θ,h,a⟩
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x y e using a.chord
  let z := fun i => S.Q i (x i)
  letI : DecidableEq (R3 × ℝ) := Classical.typeDecidableEq _
  obtain ⟨F,u,g,d⟩ := GuardGrid.pad s S.M (place S z) S.d S.positive_d
  let grid := fun i => (⟨u i % (D*2+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (D*2+1))
  obtain ⟨v,t⟩ := cut h a.ph
  let key := fun i l => v (point S N Z i l)
  let code : Finset S.label → α := fun i =>
    (grid i, f (normal S i (x i)), Dyadic.color r (S.r i), key i (x i),key i (y i))
  refine bounded_colors code ?_
  intro I sub ne col
  obtain ⟨i₀,h₀⟩ := ne
  have pad (i) (m : i ∈ I) : u i = u i₀ := by
    have l : grid i = grid i₀ := congrArg Prod.fst (col i m i₀ h₀)
    have t := congrArg Fin.val l
    change u i % (D*2+1) = u i₀ % (D*2+1) at t
    rwa [Nat.mod_eq_of_lt (g _ (sub m)),Nat.mod_eq_of_lt (g _ (sub h₀))] at t
  have same {i j} (m : i ∈ I) (n : j ∈ I) :
      f (normal S i (x i)) = f (normal S j (x j)) ∧
      Dyadic.color r (S.r i) = Dyadic.color r (S.r j) ∧
      key i (x i) = key j (x j) ∧ key i (y i) = key j (y j) := by
    have b := congrArg Prod.snd (col _ m _ n)
    simpa only [code,Prod.mk.injEq] using b
  have match₀ {i j} (m : i ∈ I) (n : j ∈ I) {u v} (hu : u ∈ i) (hv : v ∈ j)
      (k : key i u = key j v) : Matches S N Z c h i j u v := by
    unfold Matches
    linarith only [t _ _ (a.point_bound (sub m) hu) (a.point_bound (sub n) hv) k]
  have at₀ (i) (m : i ∈ I) := (e _ (sub m)).1.left
  refine ⟨N,Z,θ,h,z,⟨a.sub sub,?_,?_,fun i m => ⟨x i,at₀ i m,rfl⟩,?_⟩,
    _,F (u i₀),fun _ h => mem_image_of_mem _ (sub h),d _ _ sub pad⟩
  · intro j u₀ v₀ hv k w₀ l₀ hl
    have b := (l _ _ (norm_normal (sub u₀) (at₀ _ u₀)).le
      (norm_normal (sub w₀) (at₀ _ w₀)).le (same u₀ w₀).1).le
    have small (i) (m : i ∈ I) : 16*S.d i ≤ S.r i := by
      linarith only [a.length _ (sub m),S.positive_d _ (sub m)]
    change ‖normal S j v₀-normal S k l₀‖ ≤ 1/4
    linarith only [b,Guard.normal_diff (sub u₀) hv (at₀ _ u₀) (small j u₀),
      Guard.normal_diff (sub w₀) (at₀ _ w₀) hl (small k w₀),
      norm_sub_le_norm_sub_add_norm_sub (normal S j v₀) (normal S j (x j)) (normal S k l₀),
      norm_sub_le_norm_sub_add_norm_sub (normal S j (x j)) (normal S k (x k)) (normal S k l₀)]
  · intro i m j n r₀
    exact le_of_not_gt (fun b => r₀.not_gt (Dyadic.gap high.le (S.positive_r _ (sub n))
      (S.positive_r _ (sub m)) (same n m).2.1 b))
  intro i m j n
  have t := (e _ (sub m)).1
  exact ⟨x i,y i,x j,y j,⟨m,t.left,t.right,t.ne⟩,at₀ j n,(e _ (sub n)).1.right,
    (e _ (sub m)).2,match₀ m n (at₀ _ m) (at₀ _ n) (same m n).2.2.1,
    match₀ m n t.right (e _ (sub n)).1.right (same m n).2.2.2⟩

end
end Voronoi.Ribbon

