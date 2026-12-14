import Voronoi.Exposure.Margin

/-!
# Joining displaced pair witnesses for overlapping tests
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Fan

variable {N : R3} {P : (α → Site R3) → R3 → Prop}

def between (v w : R3) (s : ℝ) := (1-s) • v + s • w

@[fun_prop] theorem continuous_between (v w : R3) : Continuous (between v w) := by
  unfold between
  fun_prop

theorem Base.tube (g : Base L i j x N) (a : Aim L i j x V v) (b : Aim L i j x V w)
    (weak : ∀ l, (L l).score x ≤ (L i).score x)
    (openP : ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,x), P q.1 q.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 L, ∀ s ∈ Icc (0:ℝ) 1,
      Robust B i j x N V P t (between v w s) := by
  have K : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  have initial : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      0 < t → ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,between v w s),
        Robust q.1 i j x N V P t q.2 := by
    refine K.eventually_forall_of_forall_eventually ?_
    intro s hs
    have d : Continuous (fun z : ℝ × ℝ => (z.1,between v w z.2)) := by fun_prop
    have c := (d.continuousAt (x:=(0,s))).eventually (g.margin (a.between b hs) weak openP)
    filter_upwards [c] with z h p
    apply h p
    rw [between,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      a.tangent,b.tangent,mul_zero,mul_zero,add_zero]
  filter_upwards [initial.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t u p
  apply K.eventually_forall_of_forall_eventually
  intro s hs
  have d : Continuous (fun q : (α → Site R3) × ℝ => (q.1,between v w q.2)) := by fun_prop
  exact (d.continuousAt (x:=(L,s))).eventually (u _ hs p)

theorem Base.join [DecidableEq α] (g : Base L i j x N) (a : Aim L i j x S v) (b : Aim L i j x T w)
    (weak : ∀ l, (L l).score x ≤ (L i).score x)
    (openP : ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,x), P q.1 q.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 L, JoinedIn {y | Pair B i j (S ∩ T) y ∧ P B y}
      (respond B i j x N t v) (respond B i j x N t w) := by
  filter_upwards [g.tube (a.sub inter_subset_left) (b.sub inter_subset_right) weak openP] with t d
  filter_upwards [d] with B h
  refine JoinedIn.ofLine (f:=respond B i j x N t ∘ between v w) ?_ ?_ ?_ ?_
  · intro s hs
    exact ((h s hs).1.comp (continuous_between v w).continuousAt).continuousWithinAt
  · simp [between]
  · simp [between]
  · rintro _ ⟨s,hs,rfl⟩
    exact (h s hs).2

end
end Voronoi.Exposure
