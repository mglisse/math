import Voronoi.StarInputs.Data

/-!
# A common threshold on each edge and a common view cap on each star
-/

namespace Voronoi.StarInputs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies PinnedRadii
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N X Y U V W O : R3} {a d r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q : ℕ} {β : Type} {name : S.label → S.label → β}
variable {I J : Fin n → Finset S.label} {g : RayGrid}

namespace Setup
variable (p : Setup S c B A K R D ε)
include p

theorem tiny (h : i ∈ S.M) (z : ‖S.Q i x‖ ≤ ε*S.d i) : Tiny S c i x :=
  z.trans (mul_le_mul_of_nonneg_right p.small (S.positive_d _ h).le)

theorem isolated (g : Geometry c 1 B S) (e : S.Hit i x y) : Soft.UsefulAt S c B ε i x y := by
  intro T a
  have side {x y : S.label} (f : S.Hit i x y) (t : ‖S.Q i x‖ ≤ T) :
      ReadyAt S c B (fun _ => T) i x y := by
    have m := p.tiny f.mem (t.trans a)
    exact ⟨g.sep f,t,fun _ _ _ => .inl (fun u z n =>
      p.limits.partner p.gap.toRoom ⟨f.mem,f.left,z,n⟩ m (g.sep ⟨f.mem,f.left,z,n⟩))⟩
  exact ⟨side e,side e.symm⟩

theorem view_close (v : Mixed S c i x y) :
    ‖view S i-normal S i x‖ ≤ 1/100 := by
  have b : aperture S i ≤ 1/200 := by
    apply le_of_mul_le_mul_left _ v.pc
    linarith only [v.angle,p.limits.narrow v.hit,p.gap.pc]
  linarith only [Soft.close v,b]

theorem near (v : Mixed S c i x y) (w : Mixed S c j u z) : change S i j ≤ 1/4 := by
  have h := p.cap _ v.mem _ v.hit.left _ w.mem _ w.hit.left
  unfold change
  linarith only [p.view_close v,p.view_close w,h,norm_sub_rev (view S j) (normal S j u),
    norm_sub_le_norm_sub_add_norm_sub (view S i) (normal S i x) (view S j),
    norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j u) (view S j)]

end Setup

theorem Input.limit (r : Input S c B R ε x y k I) (pn : 0 < n) :
    ∃ T : ℝ, ∀ i, ‖S.Q (I i) x‖ ≤ T ∧ T ≤ ε*S.d (I i) := by
  let f (i) := ‖S.Q (I i) x‖
  obtain ⟨j,_,a⟩ := univ.exists_max_image f ⟨⟨0,pn⟩,mem_univ _⟩
  exact ⟨f j,fun i => ⟨a i (mem_univ _),r.small j i⟩⟩

end
end Voronoi.StarInputs
