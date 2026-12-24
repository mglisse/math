import Voronoi.Chords.Recenter

/-!
# Room for a second translation after taking a class of edges
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {W₀ : Table S n}

structure Reserved (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n)
    (c δ B A K R : ℝ) : Prop extends Block S F W₀ c δ B A K R where
  far : ∀ ⦃x y⦄, F x y → ∀ t, 201*S.d (W₀ t x y) < S.r (W₀ t x y)
  narrow₂ : ∀ ⦃x y⦄, F x y → 402*slope S x y ≤ δ*(c/2)
  near₂ : ∀ ⦃x y u v⦄, F x y → F u v → ∀ t s, change S (W₀ t x y) (W₀ s u v) ≤ δ/4
  short : ∀ ⦃x y u v⦄, F x y → F u v → ∀ t,
    ‖(S.L x).p‖ ≤ δ/20*S.d (W₀ t u v) ∧ ‖(S.L x).p‖ ≤ c/10000*S.d (W₀ t u v) ∧
    ‖(S.L y).p‖ ≤ c/10000*S.d (W₀ t u v) ∧ 804*width S x y ≤ δ*(c/2)^2*S.d (W₀ t u v)

namespace Reserved
variable (p : Reserved S F W₀ c δ B A K R)
include p

theorem take (e : ∀ ⦃x y⦄, G x y → F x y) {r : Fin q → Fin n} (j : StrictMono r) :
    Reserved S G (pass W₀ r) c δ B A K R :=
  ⟨p.toBlock.take e j,fun _ _ h t => p.far (e h) (r t),fun _ _ h => p.narrow₂ (e h),
    fun _ _ _ _ h k t s => p.near₂ (e h) (e k) (r t) (r s),
    fun _ _ _ _ h k t => p.short (e h) (e k) (r t)⟩

theorem sub (e : ∀ ⦃x y⦄, G x y → F x y) : Reserved S G W₀ c δ B A K R :=
  p.take e strictMono_id

theorem translated_tiny (h : F x y) (e : F u v) (t : Fin n) :
    ‖(S.inUnits (S.L x).p one_pos).Q (W₀ t u v) u‖ ≤ c/400/10*S.d (W₀ t u v) := by
  have a := p.tiny e t
  have m := p.mixed e t
  have b : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left m.pc.le m.cap
  unfold Tiny at a
  rw [translated_foot]
  linarith only [norm_sub_le (S.Q (W₀ t u v) u) (S.L x).p,a,(p.short h e t).2.1,
    mul_le_mul_of_nonneg_right b m.pd.le,mul_pos m.pc m.pd]

theorem translated_mixed (h : F x y) (e : F u v) (t : Fin n) :
    Mixed (S.inUnits (S.L x).p one_pos) (c/2) (W₀ t u v) u v := by
  have m := p.mixed e t
  have a := (p.short h e t).2.1
  have b := (p.short e e t).2.2.1
  have d := mul_pos m.pc m.pd
  let T := S.inUnits (S.L x).p one_pos
  have hit : T.Hit (W₀ t u v) u v := ⟨m.mem,m.hit.left,m.hit.right,m.hit.ne⟩
  have sc : c/2 ≤ 1 := by linarith only [m.cap]
  have z : ‖T.Q (W₀ t u v) u‖ ≤ c/2/10*T.d (W₀ t u v) := by
    unfold T
    rw [moved_d]
    linarith only [p.translated_tiny h e t,d]
  have r : 201*T.d (W₀ t u v) < T.r (W₀ t u v) := by
    change 201*(S.d _/1) < S.r _/1
    rw [div_one,div_one]
    exact p.far e t
  refine ⟨⟨pose sc hit r z,hit,half_pos m.pc,sc,z,?_,?_⟩,m.turn⟩
  · rw [moved_d,translated_foot]
    linarith only [a,d,m.big,norm_le_norm_sub_add (S.Q (W₀ t u v) v) (S.L x).p]
  rw [moved_d]
  exact (moved_p _ _ _).trans (by linarith only [a,b,d,norm_sub_le (S.L v).p (S.L x).p])

theorem drift (h : F x y) (e : F u v) (t : Fin n) :
    ‖view S (W₀ t u v) - view (S.inUnits (S.L x).p one_pos) (W₀ t u v)‖ ≤ δ/8 := by
  have m := p.mixed e t
  have a := (p.short h e t).1
  have b : S.d (W₀ t u v) ≤ ‖S.X (W₀ t u v)‖ := by
    have r : ‖S.X (W₀ t u v) - S.Q (W₀ t u v) u‖ = S.r (W₀ t u v) :=
      (S.s.mark _ m.mem).radius _ m.hit.left
    linarith only [p.far e t,r,m.tiny,m.pd,mul_le_mul_of_nonneg_right m.cap m.pd.le,
      norm_sub_le (S.X (W₀ t u v)) (S.Q (W₀ t u v) u)]
  have l := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos (by norm_num) m.ps)
    (p.narrow e)) m.pc.le
  apply le_of_mul_le_mul_left _ m.length
  linarith only [a,mul_le_mul_of_nonneg_left b l.le,mul_pos l m.pd,
    direction_move m.toPose (p.translated_mixed h e t).toPose]

theorem shift (h : F x y) :
    Run (S.inUnits (S.L x).p one_pos) F W₀ (c/2) δ R := by
  refine ⟨fun _ _ e t => p.translated_mixed h e t,fun _ _ e => p.narrow₂ e,?_,?_⟩
  · intro j k u v e f t s
    let T := S.inUnits (S.L x).p one_pos
    let i := W₀ t j k
    let l := W₀ s u v
    have a := norm_sub_le_norm_sub_add_norm_sub (view T i) (view S i) (view T l)
    have b := norm_sub_le_norm_sub_add_norm_sub (view S i) (view S l) (view T l)
    rw [norm_sub_rev (view T i) (view S i)] at a
    have z := p.near₂ e f t s
    unfold change at z ⊢
    linarith only [a,b,z,p.drift h e t,p.drift h f s]
  intro j k u v e f t s l
  rw [moved_d,moved_d]
  exact p.grow e f l

end Reserved

end
end Voronoi.Chords
