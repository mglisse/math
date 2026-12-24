import Voronoi.Chords.Schedule

/-!
# The ordered graph test on copies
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

def Useful (S : Sample R3 χ) (c B ε : ℝ) (i : Finset S.label) (x y : S.label) :=
  (‖S.Q i x‖ ≤ ε*S.d i → Ready S c B ε i x y) ∧
  (‖S.Q i y‖ ≤ ε*S.d i → Ready S c B ε i y x)

namespace Parameters
variable (d : Parameters P c B A K R) (V : Motion χ)

def code (S : Sample R3 χ) (W₀ : Table S n) (ε : ℝ) (a : Keys (Fin d.patches)) (t : Fin n)
    (x y : S.label) :=
  match a with
  | none => ¬‖S.Q (W₀ t x y) x‖ ≤ ε*S.d (W₀ t x y) ∧ ¬‖S.Q (W₀ t x y) y‖ ≤ ε*S.d (W₀ t x y)
  | some (true,l) => ‖S.Q (W₀ t x y) x‖ ≤ ε*S.d (W₀ t x y) ∧ d.cell (view S (W₀ t x y)) = l
  | some (false,l) => ‖S.Q (W₀ t x y) y‖ ≤ ε*S.d (W₀ t x y) ∧ d.cell (view S (W₀ t x y)) = l

theorem cover (S : Sample R3 χ) (W₀ : Table S n) (ε : ℝ) (t : Fin n) (x y : S.label) :
    ∃ a, d.code S W₀ ε a t x y := by
  by_cases e : ‖S.Q (W₀ t x y) x‖ ≤ ε*S.d (W₀ t x y)
  · exact ⟨some (true,d.cell (view S (W₀ t x y))),e,rfl⟩
  by_cases f : ‖S.Q (W₀ t x y) y‖ ≤ ε*S.d (W₀ t x y)
  · exact ⟨some (false,d.cell (view S (W₀ t x y))),f,rfl⟩
  exact ⟨none,e,f⟩

theorem table_price {W₀ : Table S (d.size V)} (a : Schedule.Located S F W₀)
    (g : Limits c (P.atQ 0).δ B S) (p : Schedule S F W₀ r) (rr : R ≤ r)
    (pe : 0 < ε) (le : ε ≤ c^2/10000) (step : 20100 < ε*r)
    (use : ∀ ⦃x y⦄, F x y → ∀ t, Useful S c B ε (W₀ t x y) x y)
    (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name K (slope S)) (vol : Locked S name K (volume S)) :
    Price π₀ name F (d.cost V (levels S.n)) := by
  refine Price.steps (m:=d.span V) (d.code S W₀ ε) (Nat.lt_succ_self _)
    (fun x y _ t => d.cover S W₀ ε t x y) ?_
  intro key w
  let G := fun x y => F x y ∧ ∀ t, d.code S W₀ ε key (w t) x y
  have sub : ∀ ⦃x y⦄, G x y → F x y := fun _ _ h => h.1
  have z : Schedule S G W₀ R := (p.shrink rr).take sub strictMono_id
  have loc : Schedule.Located S G W₀ := fun _ _ h => a (sub h)
  have tiny : ∀ {i x y}, Ready S c B ε i x y → i ∈ S.M → Tiny S c i x :=
    fun l m => l.small.trans (mul_le_mul_of_nonneg_right le (S.positive_d _ m).le)
  cases key with
  | none =>
    have l : V.need ≤ d.span V + 1 := by unfold span; omega
    have u : ε ≤ 1 := by linarith only [le,pow_le_one₀ d.room.pc.le d.room.cap (n:=2)]
    have q := (p.take sub w.strictMono).motion V (levels S.n) l pe u step
      (fun _ _ h t => loc h (w t)) (fun _ _ h => h.2)
    exact (Price.sparse q S.rank_size).grow (Nat.le_add_right _ _)
  | some pair =>
    obtain ⟨i,u⟩ := pair
    cases i
    · have h : ∀ ⦃x y⦄, G x y → ∀ t, Ready S c B ε (W₀ (w t) x y) y x :=
        fun _ _ e t => (use e.1 _).2 (e.2 t).1
      exact (d.price_ready V (limit:=fun i => ε*S.d i) loc.swap g z.swap w u
        (fun _ _ e t => ⟨tiny (h e t) (z.hit e _).mem,(e.2 t).2⟩)
        (fun _ _ e => h e) left lock vol).symm.grow (Nat.le_add_left _ _)
    have h : ∀ ⦃x y⦄, G x y → ∀ t, Ready S c B ε (W₀ (w t) x y) x y :=
      fun _ _ e t => (use e.1 _).1 (e.2 t).1
    exact (d.price_ready V (limit:=fun i => ε*S.d i) loc g z w u
      (fun _ _ e t => ⟨tiny (h e t) (z.hit e _).mem,(e.2 t).2⟩)
      h left lock vol).grow (Nat.le_add_left _ _)

theorem price (a : Positioned S) (g : Geometry c (P.atQ 0).δ B S)
    (b : Series S S.d (d.size V) R) (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name K (slope S)) (vol : Locked S name K (volume S)) :
    Price π₀ name b.record (d.cost V (levels S.n)) := by
  obtain ⟨W₀,p⟩ := schedule b
  exact d.table_price V (fun _ _ h t z e => a _ (p.hit h t).mem _ ((p.hit h t).mem_of e))
    g.toLimits p le_rfl (by have := d.room.pc; positivity) le_rfl d.room.moving
    (fun _ _ e t => ⟨g.ready d.room (p.hit e t),g.ready d.room (p.hit e t).symm⟩) left lock vol

theorem trial (g : Geometry c (P.atQ 0).δ B S)
    (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name K (slope S)) (vol : Locked S name K (volume S)) :
    Trial S π₀ name (d.size V) R (d.cost V) := by
  intro O U h pos b
  have eq : S.d = ((S.inUnits O one_pos).within U h).d :=
    funext fun _ => (moved_d S O _).symm
  have l : Locked (S.inUnits O one_pos) name K (slope (S.inUnits O one_pos)) :=
    fun _ _ _ _ _ e f => lock ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩
  have v : Locked (S.inUnits O one_pos) name K (volume (S.inUnits O one_pos)) := by
    rw [volume_shift]
    exact fun _ _ _ _ _ e f => vol ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩
  revert b
  rw [eq]
  intro b
  exact d.price V pos ((g.shift O).sub h) b left (l.sub h) (v.sub h)

theorem cost_at {j₀ : ℕ} (d : Parameters P c B A K R) (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) :
    Agreement.Bound j₀ (d.cost V) := by
  have p := (OneBand.density pz).mul (Agreement.Bound.const (2*(d.endsN*2)))
  have a : Agreement.Bound j₀ d.toRegular.cost :=
    (p.mul (.const _)).add ((p.mul (.const _)).mul (.const _))
  have b : Agreement.Bound j₀ (fastFee V P) :=
    (Agreement.Bound.const _).mul (pv.add pz)
  have f : Agreement.Bound j₀ (d.branch V) :=
    (a.add (OneBand.density b)).mul (.const _)
  exact ((OneBand.density pv).add (f.add f)).mul (.const _)

theorem count_at {j₀ : ℕ} (d : Parameters P c B A K R) (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) : Guard.Bound (χ:=χ) (Geometry c (P.atQ 0).δ B) (Agreement.Bound j₀) := by
  refine Copies.reduce_at V P pv pz d.room.pk (d.cost_at V pv pz) (R:=R) (n:=d.size V) ?_
  intro S g
  exact ⟨slope S,volume S,fun _ h _ _ _ _ e l v => d.trial V (g.sub h) e l v⟩

theorem count (d : Parameters P c B A K R) (V : Motion χ) : Guard.Bound (χ:=χ) (Geometry c (P.atQ 0).δ B) := 
  (d.count_at V (V.slow _).iterated P.slow.iterated).classical_rate

end Parameters

end
end Voronoi.Chords
