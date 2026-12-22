import Voronoi.Ribbon.Align

/-!
# All diameters, angles and transverse widths
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

def Region (c M : ℝ) (S : Sample R3) := ∃ N θ w, Wide S N c θ w ∧ 2*θ ≤ c ∧
  (∀ i ∈ S.M, 4000*S.d i < S.r i) ∧ ∀ i ∈ S.M, 100*M*S.d i ≤ w i

theorem region (V : Motion) (t : Setup P c ε M) : Guard.Bound (χ:=none) (Region c M) := by
  refine (prepared V t).split (Guard.Bound.of_feasible (thick V P t.pc (P.atQ 0).pos)) ?_
  rintro S ⟨N,θ,w,p,s,z,h⟩
  let f := fun i => decide (16000000*θ*w i ≤ (P.atQ 0).δ*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases e : f i = true
  · refine .inl ⟨N,θ,w,p.sub sub,s,fun _ m => z _ (sub m),fun _ m => h _ (sub m),?_⟩
    intro j m
    exact of_decide_eq_true ((mem_fiber.mp m).2.trans e)
  refine .inr ⟨N,θ,w,p.sub sub,by linarith only [s,t.cap],?_⟩
  intro j m
  exact le_of_not_ge (fun r => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true r)))

theorem far (V : Motion) (P : Angles) (a : 0 < τ) (t : Setup P c ε b)
    (u : 10000*c ≤ τ) (sq : c ≤ τ*τ) : Guard.Bound (χ:=none) (farTag τ c b).Good := by
  have cap : Guard.Bound (χ:=none) (fun S => ∃ N, Region c b (orient S N)) := by
    obtain ⟨f,s,h⟩ := region V t
    exact ⟨f,s,fun S ⟨N,q⟩ => h (orient S N) q⟩
  refine FamilyTag.count V P a (div_pos t.pc (by norm_num : (0:ℝ) < 16)) ?_
  refine (Guard.Bound.of_feasible (Guard.wide_count V P 4000)).split cap ?_
  intro S p
  obtain ⟨N,θ,w,q,r,d⟩ := oriented t.pc t.cap u sq t.big p
  let f := fun i => decide (S.r i ≤ 4000*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ (orient S N).M := fun _ h => (mem_fiber.mp h).1
  by_cases e : f i = true
  · exact .inl (fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans e))
  refine .inr ⟨N,N,θ,w,q.sub sub,by linarith only [r],?_,fun _ m => d _ (sub m)⟩
  intro j m
  exact lt_of_not_ge fun r => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true r))

theorem all_ranges (V : Motion) (P : Angles) (a : 0 < τ) : Guard.Bound (χ:=none) (Good τ) := by
  let c := min (min τ 1/10000) (τ*τ)
  have pc : 0 < c := by unfold c; positivity
  have t₀ : c ≤ min τ 1/10000 := min_le_left _ _
  have cap : c ≤ 1 := by linarith only [t₀,min_le_right τ (1:ℝ)]
  have l : 10000*c ≤ τ := by linarith only [t₀,min_le_left τ (1:ℝ)]
  obtain ⟨ε,b,t⟩ := setup P pc cap
  have large : 1000000 ≤ 1000000*b := by linarith only [t.big]
  let δ := c/(1000000*b)
  have pd : 0 < δ := div_pos pc (by linarith only [large])
  have eq : δ*(1000000*b) = c := div_mul_cancel₀ _ (by linarith only [large])
  refine (Pin.all_ranges V P pd).split (far V P a t l (min_le_right _ _)) ?_
  rintro S ⟨r,h⟩
  choose! s W rel using (show ∀ i ∈ S.M, ∃ s W, Profile r S.L τ i (S.X i) s (S.d i) W from h)
  let f := fun i => decide (c*W i ≤ 1000000*b*S.d i)
  refine ⟨f,?_⟩
  intro i _
  by_cases e : f i = true
  · left
    intro j m
    have r₀ : c*W j ≤ 1000000*b*S.d j := of_decide_eq_true ((mem_fiber.mp m).2.trans e)
    refine ⟨s j,thin (S:=S) (rel _ (mem_fiber.mp m).1) pd
      (by linarith only [pc,l,eq,mul_le_mul_of_nonneg_left large pd.le]) ?_⟩
    apply le_of_mul_le_mul_left _ (by linarith only [large] : 0 < 1000000*b)
    rw [← mul_assoc,mul_comm _ δ,eq]
    exact r₀
  refine .inr ⟨r,?_⟩
  intro j m
  exact ⟨s j,W j,rel _ (mem_fiber.mp m).1,lt_of_not_ge
    (fun r => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true r)))⟩

end
end Voronoi.Ribbon

