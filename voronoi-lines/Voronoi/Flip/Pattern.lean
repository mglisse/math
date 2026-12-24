import Voronoi.Flip.Shift

/-!
# The binary construction with one matching per coordinate
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

structure Pattern (ε : ℝ) (m : ℕ) (ι : Type) [Fintype ι] where
  a : ι → ℝ
  b : ι → ℝ
  E : Finset (ι × ι)
  inject : Function.Injective a
  size : Fintype.card ι = 2^m
  count : 2*E.card = m*Fintype.card ι
  hit : ∀ e ∈ E, ∃ x w, Hit ε a b e.1 e.2 x w

theorem Pattern.double [Fintype ι] (g : Pattern ε m ι) (pe : 0 < ε) :
    Nonempty (Pattern ε (m+1) (ι × Bool)) := by
  have keep : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ e ∈ g.E, ∀ d : Bool, ∃ x w,
      Hit ε (bits g.a s) (bits g.b s⁻¹) (e.1,d) (e.2,d) x w := by
    refine g.E.eventually_all.mpr fun e h => eventually_all.mpr fun d => ?_
    obtain ⟨x,w,f⟩ := g.hit e h
    exact (f.copy d).mono fun _ q => ⟨x,w,q⟩
  have more := eventually_all.mpr (shifted_new pe g.inject g.b)
  obtain ⟨s,inj,old,new⟩ := ((bits_injective g.inject).and (keep.and more)).exists
  refine ⟨bits g.a s, bits g.b s⁻¹,edges g.E,inj,?_,?_,?_⟩
  · rw [Fintype.card_prod,g.size,Fintype.card_bool,pow_succ]
  · rw [edges_card,Fintype.card_prod,Fintype.card_bool]
    have := g.count
    nlinarith
  intro e h
  rcases mem_union.mp h with u|u
  · rcases mem_union.mp u with h|h <;> obtain ⟨p,v,rfl⟩ := mem_image.mp h
    · exact old p v false
    · exact old p v true
  · obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact ⟨_,_,new i⟩

theorem patterns (pe : 0 < ε) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Pattern ε m ι) := by
  induction m with
  | zero =>
    exact ⟨Unit,inferInstance,⟨fun _ => 0, fun _ => 0,∅,fun _ _ _ => Subsingleton.elim _ _,
      by simp,by simp,by simp⟩⟩
  | succ m ih =>
    obtain ⟨ι,_,⟨g⟩⟩ := ih
    exact ⟨ι × Bool,inferInstance,g.double pe⟩

theorem Hit.speed (h : Hit ε a b i j x w) :
    |x| * |b i-b j| = a j-a i := by
  rw [← abs_mul,show x*(b i-b j) = a j-a i by linarith only [h.eq]]
  exact abs_of_pos (sub_pos.mpr h.rise)

theorem Hit.tilt (h : Hit ε a b i j x w) : b i-b j ≠ 0 := by
  intro u
  have l := h.speed
  rw [u, abs_zero,mul_zero] at l
  linarith only [l,h.rise]

end
end Voronoi.Flip
