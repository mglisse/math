import Voronoi.Chords.Geometry

/-!
# A witness for every edge in every part of the diameter list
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

structure Schedule (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n) (R : ℝ) :
    Prop where
  hit : ∀ ⦃x y⦄, F x y → ∀ t, S.Hit (W₀ t x y) x y
  step : Gaps S F W₀ R

theorem schedule (a : Series S S.d n R) : ∃ W₀ : Table S n, Schedule S a.record W₀ R := by
  choose! w h l using fun (t : Fin n) (x y : S.label) (g : a.record x y) => g t
  exact ⟨w,fun x y g t => l t x y g,
    fun x y u v e f t s lt => (a.gaps lt _ (h t x y e) _ (h s u v f)).le⟩

namespace Schedule
variable {W₀ : Table S n} (p : Schedule S F W₀ R)
include p

theorem take (e : ∀ ⦃x y⦄, G x y → F x y) {r : Fin q → Fin n} (j : StrictMono r) :
    Schedule S G (pass W₀ r) R :=
  ⟨fun _ _ h t => p.hit (e h) (r t),fun _ _ _ _ h k _ _ l => p.step (e h) (e k) (j l)⟩

theorem swap : Schedule S (fun x y => F y x) (fun t x y => W₀ t y x) R :=
  ⟨fun _ _ h t => (p.hit h t).symm,fun _ _ _ _ h k _ _ l => p.step h k l⟩

def Located (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n) :=
  ∀ ⦃x y⦄, F x y → ∀ t z, z = x ∨ z = y → ‖S.Q (W₀ t x y) z‖ ≤ 201*S.d (W₀ t x y)

omit p in
theorem Located.swap (a : Located S F W₀) :
    Located S (fun x y => F y x) (fun t x y => W₀ t y x) :=
  fun _ _ h t z e => a h t z e.symm

theorem shrink (l : r ≤ R) : Schedule S F W₀ r :=
  ⟨p.hit,fun _ _ _ _ e h t _ lt =>
    (mul_le_mul_of_nonneg_right l (S.positive_d _ (p.hit e t).mem).le).trans (p.step e h lt)⟩

theorem motion (V : Motion χ) (q : ℕ) (size : V.need ≤ n) (pe : 0 < ε) (le : ε ≤ 1)
    (step : 20100 < ε*R) (a : Located S F W₀)
    (both : ∀ ⦃x y⦄, F x y → ∀ t, ¬‖S.Q (W₀ t x y) x‖ ≤ ε*S.d (W₀ t x y) ∧
      ¬‖S.Q (W₀ t x y) y‖ ≤ ε*S.d (W₀ t x y)) :
    Sparse univ F q (V.price V.need (levels S.n)) := by
  have b := p.take (fun _ _ h => h) (mono_part size)
  refine moving_table V q le_rfl pe le b.step step ?_
  intro x y g t
  have h := b.hit g t
  refine ⟨h,fun k m => ⟨?_,a g _ k m⟩⟩
  rcases m with rfl|rfl
  · exact le_of_not_ge (both g (part size t)).1
  exact le_of_not_ge (both g (part size t)).2

end Schedule

structure Parameters (P : Angles χ) (c B A K R : ℝ) extends Tests P c B K R where
  room : Room c (P.atQ 0).δ B A K R
  patches : ℕ
  cell : R3 → Fin patches
  close : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → cell X = cell Y → ‖X-Y‖ < (P.atQ 0).δ/4

namespace Parameters
variable (d : Parameters P c B A K R) (V : Motion χ)

def span := V.need + (2*d.rows V+1)
def size := Fintype.card (Keys (Fin d.patches))*d.span V+1

def cost (h : ℕ) :=
  (density (V.price V.need h)+(d.branch V h+d.branch V h)) *
    (2*Fintype.card (Keys (Fin d.patches)) ^ d.size V)

theorem slow_cost : Slow (d.cost V) :=
  ((V.slow _).density.add ((d.slow_branch V).add (d.slow_branch V))).mul (Slow.const _)

variable {W₀ : Table S n}

theorem price_ready {limit : Finset S.label → ℝ} (a : Schedule.Located S F W₀) (g : Limits c (P.atQ 0).δ B S)
    (p : Schedule S F W₀ R) (r : Fin (d.span V+1) ↪o Fin n) (l : Fin d.patches)
    (tag : ∀ ⦃x y⦄, F x y → ∀ t,
      Tiny S c (W₀ (r t) x y) x ∧ d.cell (view S (W₀ (r t) x y)) = l)
    (supply : ∀ ⦃x y⦄, F x y → ∀ t, ReadyAt S c B limit (W₀ (r t) x y) x y)
    (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name K (slope S)) (vol : Locked S name K (volume S)) :
    Price π₀ name F (d.branch V (levels S.n)+d.branch V (levels S.n)) := by
  have len : 2*d.rows V+1 ≤ d.span V := Nat.le_add_left _ _
  let f := fun t => Count.tail r (part len t)
  have m : StrictMono f := (Count.tail r).strictMono.comp (mono_part len)
  have b := p.take (fun _ _ h => h) m
  have w : Reserved S F (pass W₀ f) c (P.atQ 0).δ B A K R := by
    refine g.reserve (limit:=limit) d.room b.hit b.step (fun _ _ e t => supply e (part len t).succ)
      ?_ (fun _ _ e t => (tag e (part len t).succ).1) ?_
    · intro x y u v e h t
      exact d.room.basePoint (p.hit e (r 0)) (a e _) (p.step e h (first_tail r (part len t)))
    intro x y u v e h t s
    have unit : ∀ ⦃x y⦄, F x y → ∀ t, ‖view S (W₀ (r t) x y)‖ = 1 := by
      intro i j k z
      have u₀ := p.hit k (r z)
      have a₀ := (tag k z).1
      unfold Tiny at a₀
      have o := S.positive_d _ u₀.mem
      have small : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left d.room.pc.le d.room.cap
      exact (pose d.room.cap u₀ (g.far _ u₀.mem) (by
        linarith only [a₀,mul_le_mul_of_nonneg_right small o.le,mul_pos d.room.pc o])).unit
    exact (d.close _ _ (unit e (part len t).succ).le (unit h (part len s).succ).le
      ((tag e _).2.trans (tag h _).2.symm)).le
  exact d.mixed V w left lock vol

end Parameters

end
end Voronoi.Chords
