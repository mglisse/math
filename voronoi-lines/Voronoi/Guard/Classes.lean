import Voronoi.Guard.Count

/-!
# Partition by tree, radius class, and presence of protection
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)} {T : ℝ}

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem grids {j₀ : ℕ} (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) :
    Bound (χ:=χ) (fun S => Patch A H S ∧ ∃ z, Sites K ρ S z) (Agreement.Bound j₀) := by
  obtain ⟨D,s⟩ := Spatial.packing (R3 × ℝ) 8
  refine (ready p V pv pz).partition (D*2+1) ?_
  rintro S ⟨w,z,a⟩
  letI : DecidableEq (R3 × ℝ) := Classical.typeDecidableEq _
  obtain ⟨F,u,l,d⟩ := GuardGrid.pad s S.M (place S z) S.d S.positive_d
  refine ⟨ℕ,u,?_,?_⟩
  · have sub : S.M.image u ⊆ range (D*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (l i hi)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have sub : (S.piece u i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨w.sub sub,z,a.sub sub,_,F (u i),fun _ h => mem_image_of_mem _ (sub h),
    d _ _ sub (fun _ m => (mem_fiber.mp m).2)⟩

theorem protected_count {j₀ : ℕ} (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) :
    Bound (χ:=χ) (fun S => Patch A H S ∧ ∀ i ∈ S.M, Guarded ρ S i) (Agreement.Bound j₀) := by
  obtain ⟨m,high⟩ := pow_unbounded_of_one_lt (max 8 (16*K)) (by norm_num : (1:ℝ) < 2)
  refine (grids p V pv pz).partition (m+1) ?_
  rintro S ⟨a,t⟩
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x h e using (show ∀ i ∈ S.M, ∃ x ∈ i, Protected S ρ i x from t)
  let f := Dyadic.color m ∘ S.r
  refine ⟨Fin (m+1),f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨a.sub sub,fun j => S.Q j (x j),fun j m => ⟨x j,h j (sub m),(e j (sub m)).sub sub,rfl⟩,?_⟩
  intro j u l v r
  have d : f l = f j := (mem_fiber.mp v).2.trans (mem_fiber.mp u).2.symm
  exact le_of_not_gt (fun b => r.not_gt (Dyadic.gap high.le (S.positive_r _ (sub v))
    (S.positive_r _ (sub u)) d b))

theorem both {j₀ : ℕ} (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) : Bound (χ:=χ) (Patch A H) (Agreement.Bound j₀) := by
  refine (protected_count p V pv pz).split (.from_feasible (exposed_count p V pv pz)) ?_
  intro S w
  let f := fun i => decide (Guarded ρ S i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · refine .inl ⟨w.sub sub,?_⟩
    intro j h
    obtain ⟨x,hx,c⟩ := (show Guarded ρ S j from of_decide_eq_true ((eq _ h).trans z))
    exact ⟨x,hx,c.sub sub⟩
  exact .inr (exposed p w sub (fun _ h e => z ((eq _ h).symm.trans (decide_eq_true e))))

end
end Voronoi.Guard
