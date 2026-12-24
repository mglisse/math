import Voronoi.Chords.Initial

/-!
# The separated-contact hypotheses used by the diameter test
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

structure Limits (c δ B : ℝ) (S : Sample R3 χ) : Prop where
  far : ∀ i ∈ S.M, 201*S.d i < S.r i
  trim : ∀ ⦃i x y⦄, S.Hit i x y → 20*B*slope S x y ≤ c
  narrow : ∀ ⦃i x y⦄, S.Hit i x y → 402*slope S x y ≤ δ*(c/2)

structure Geometry (c δ B : ℝ) (S : Sample R3 χ) : Prop extends Limits c δ B S where
  sep : ∀ ⦃i x y⦄, S.Hit i x y → 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)

/-- Data at one selected edge. Further winners can use the second
alternative if they are too close to the small contact. -/
structure ReadyAt (S : Sample R3 χ) (c B : ℝ) (limit : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) : Prop where
  long : 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)
  small : ‖S.Q i x‖ ≤ limit i
  supply : ∀ {q : ℕ} {I : Fin q → Finset S.label}, Mixed S c i x y →
    (∀ t, Mixed S c (I t) x y) → (∀ t, ‖S.Q (I t) x‖ ≤ limit (I t)) →
    Alternatives S c B i x y I

abbrev Ready (S : Sample R3 χ) (c B ε : ℝ) :=
  ReadyAt S c B (fun i => ε*S.d i)

namespace Limits
variable (p : Limits c δ B S)
include p

theorem sub {U} (m : U ⊆ S.M) : Limits c δ B (S.within U m) :=
  ⟨fun _ h => p.far _ (m h),fun _ _ _ e => p.trim ⟨m e.mem,e.left,e.right,e.ne⟩,
    fun _ _ _ e => p.narrow ⟨m e.mem,e.left,e.right,e.ne⟩⟩

theorem shift (O : R3) : Limits c δ B (S.inUnits O one_pos) := by
  refine ⟨fun i e => ?_,fun _ _ _ e => p.trim ⟨e.mem,e.left,e.right,e.ne⟩,
    fun _ _ _ e => p.narrow ⟨e.mem,e.left,e.right,e.ne⟩⟩
  change 201*(S.d i/1) < S.r i/1
  rw [div_one,div_one]
  exact p.far _ e

theorem partner (r : Room c δ B A K R) (h : S.Hit i x y) (a : Tiny S c i x)
    (z : 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) : Partner S c i x y := by
  have d := S.positive_d i h.mem
  have l : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left r.pc.le r.cap
  unfold Tiny at a
  rw [dist_eq_norm] at z
  refine ⟨h,?_,?_⟩
  · linarith only [z,a,norm_sub_le (S.Q i x) (S.Q i y),
      mul_le_mul_of_nonneg_right l d.le,mul_pos r.pc d]
  linarith only [p.narrow h,mul_le_mul_of_nonneg_right r.capδ r.pc.le,r.cap]

theorem isolated (r : Room c δ B A K R) (h : S.Hit i x y) (a : Tiny S c i x)
    (b : ‖S.Q i x‖ ≤ ε*S.d i)
    (l : ∀ z ∈ i, x ≠ z → 5*c*S.d i ≤ dist (S.Q i x) (S.Q i z)) :
    Ready S c B ε i x y :=
  ⟨l _ h.right h.ne,b,fun _ _ _ => .inl (fun z m d =>
    p.partner r ⟨h.mem,h.left,m,d⟩ a (l z m d))⟩

theorem mixed (r : Room c δ B A K R) (h : S.Hit i x y)
    (a : Tiny S c i x) (o : BasePoint S c δ B x y (S.d i))
    (s : 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) :
    Mixed S c i x y := by
  have z := p.partner r h a s
  have d := S.positive_d i h.mem
  have l : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left r.pc.le r.cap
  unfold Tiny at a
  have t : ‖S.Q i x‖ ≤ c/10*S.d i := by
    linarith only [a,mul_le_mul_of_nonneg_right l d.le,mul_pos r.pc d]
  exact ⟨⟨pose r.cap h (p.far i h.mem) t,h,r.pc,r.cap,t,z.far,by
    linarith only [o.off,mul_pos r.pc d]⟩,by linarith only [z.cap]⟩

theorem reserve {limit : Finset S.label → ℝ} {W₀ : Table S (n+1)} (r : Room c δ B A K R)
    (hit : ∀ ⦃x y⦄, F x y → ∀ t, S.Hit (W₀ t x y) x y)
    (g : Gaps S F W₀ R)
    (ready : ∀ ⦃x y⦄, F x y → ∀ t, ReadyAt S c B limit (W₀ t x y) x y)
    (base : ∀ ⦃x y u v⦄, F x y → F u v → ∀ t, BasePoint S c δ B x y (S.d (W₀ t u v)))
    (tiny : ∀ ⦃x y⦄, F x y → ∀ t, Tiny S c (W₀ t x y) x)
    (near : ∀ ⦃x y u v⦄, F x y → F u v → ∀ t s, change S (W₀ t x y) (W₀ s u v) ≤ δ/4) :
    Reserved S F W₀ c δ B A K R := by
  have a : Run S F W₀ c δ R := by
    refine ⟨fun _ _ e t => p.mixed r (hit e t) (tiny e t) (base e e t) (ready e t).long,?_,?_,g⟩
    · intro x y e
      linarith only [p.narrow (hit e 0),mul_pos r.pd r.pc]
    intro x y u v e f t s
    linarith only [near e f t s,r.pd]
  have b : Block S F W₀ c δ B A K R := by
    refine ⟨a,r.toControl,r.capδ,tiny,?_,fun _ _ e => p.trim (hit e 0),
      fun _ _ _ _ h k t => ⟨(base h k t).left,(base h k t).right⟩,
      fun _ _ _ _ h k t => ⟨(base h k t).tiny,(base h k t).trim⟩⟩
    intro x y e t
    exact (ready e t).supply (a.mixed e t) (a.mixed e) (fun s => (ready e s).small)
  exact ⟨b,fun _ _ e t => p.far _ (hit e t).mem,fun _ _ e => p.narrow (hit e 0),near,
    fun _ _ _ _ h k t => ⟨(base h k t).adjust,(base h k t).small,
      (base h k t).off,(base h k t).ratio⟩⟩

end Limits

namespace Geometry
variable (p : Geometry c δ B S)
include p

theorem sub {U} (m : U ⊆ S.M) : Geometry c δ B (S.within U m) :=
  ⟨p.toLimits.sub m,fun _ _ _ e => p.sep ⟨m e.mem,e.left,e.right,e.ne⟩⟩

theorem shift (O : R3) : Geometry c δ B (S.inUnits O one_pos) := by
  refine ⟨p.toLimits.shift O,?_⟩
  intro i x y e
  rw [moved_d,translated_foot,translated_foot,dist_eq_norm,sub_sub_sub_cancel_right,
    ← dist_eq_norm]
  exact p.sep ⟨e.mem,e.left,e.right,e.ne⟩

theorem ready (r : Room c δ B A K R) (h : S.Hit i x y) (a : Tiny S c i x) :
    Ready S c B (c^2/10000) i x y :=
  p.toLimits.isolated r h a a (fun _ m d => p.sep ⟨h.mem,h.left,m,d⟩)

end Geometry

end
end Voronoi.Chords
