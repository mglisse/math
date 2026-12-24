import Voronoi.Copies.Shades
import Voronoi.Copies.Count

/-!
# Two numerical keys per pair in the diameter test
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

open Short
variable {S : Sample R3 χ} {B R : ℝ} {cost : ℕ → ℕ}
variable {s : S.label → S.label → ℝ} {z : S.label → S.label → β}

/-- If all partner values fit a bounded interval at a mark,
two edges using this copy have comparable pair values. -/
def Locked (S : Sample R3 χ) (z : S.label → S.label → β) (B : ℝ)
    (s : S.label → S.label → ℝ) :=
  ∀ ⦃i j x y u⦄, S.Hit i x y → S.Hit j x u → z x y = z x u →
    Fits B s i x → s x y ≤ 2*B*s x u

omit [Fintype β] in
theorem Locked.sub (h : Locked S z B s) {U} (m : U ⊆ S.M) :
    Locked (S.within U m) z B s :=
  fun _ _ _ _ _ g t => h ⟨m g.mem,g.left,g.right,g.ne⟩ ⟨m t.mem,t.left,t.right,t.ne⟩

omit [Fintype β] in
theorem locked (b : 0 < B) (read : β → Option ℤ)
    (t : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, x ≠ y → read (z x y) = field B s i x) :
    Locked S z B s := by
  intro i j x y u e d eq fit
  exact comparable b fit e.right e.ne d.right d.ne
    ((t i e.mem x e.left y e.right e.ne).symm.trans ((congrArg read eq).trans
      (t j d.mem x d.left u d.right d.ne)))

/-- The selected keys are constant on a pair. Origins are chosen
only after passing to the classes used by the spatial order. -/
theorem reduce_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (b : 0 < B) (f : Agreement.Bound j₀ cost)
    {Q : Sample R3 χ → Prop}
    (plan : ∀ S, Q S → ∃ s t : S.label → S.label → ℝ, ∀ U, ∀ m : U ⊆ S.M,
      ∀ {β : Type} [Fintype β] (p : β → S.label) (v : S.label → S.label → β),
      (∀ x y, p (v x y) = x) → Locked (S.within U m) v B s → Locked (S.within U m) v B t →
        Trial (S.within U m) p v n R cost) : Guard.Bound (χ:=χ) Q (Agreement.Bound j₀) := by
  obtain ⟨J,g⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  refine (count (n:=n) (R:=R) V P pv pz f).partition (((J+2)^2)^4) ?_
  intro S h
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  obtain ⟨s,t,r⟩ := plan S h
  obtain ⟨δ,c,m,a⟩ := marked g.le s t
  refine ⟨δ,c,m,?_⟩
  intro i l
  obtain ⟨p,v,w,read,u,k,d⟩ := encode (α:=S.label) (a i l)
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨S.label ×ₗ S.label,inferInstance,inferInstance,p,v,w,u,r _ sub p v k ?_ ?_⟩
  · exact locked b (Prod.fst ∘ read) fun _ m _ e _ y ne => congrArg Prod.fst (d _ m _ e _ y ne)
  exact locked b (Prod.snd ∘ read) fun _ m _ e _ y ne => congrArg Prod.snd (d _ m _ e _ y ne)

theorem reduce (V : Motion χ) (P : Angles χ) (b : 0 < B) (f : Slow cost)
    {Q : Sample R3 χ → Prop}
    (plan : ∀ S, Q S → ∃ s t : S.label → S.label → ℝ, ∀ U, ∀ m : U ⊆ S.M,
      ∀ {β : Type} [Fintype β] (p : β → S.label) (v : S.label → S.label → β),
      (∀ x y, p (v x y) = x) → Locked (S.within U m) v B s → Locked (S.within U m) v B t →
        Trial (S.within U m) p v n R cost) : Guard.Bound (χ:=χ) Q := 
  (reduce_at V P (V.slow _).iterated P.slow.iterated b f.iterated plan).classical_rate

end
end Voronoi.Copies
