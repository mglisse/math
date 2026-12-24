import Voronoi.Chords.Regular

/-!
# A common choice between bounded arms and a large arm at every step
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

structure RayGrid where
  n : ℕ
  cell : R3 → Fin n
  close : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → cell X = cell Y → ‖X-Y‖ < 1/100

namespace RayGrid

variable (d : RayGrid) {W₀ : Table S n}

def tag (S : Sample R3 χ) (c : ℝ) (W₀ : Table S n) (b : Fin n → S.label → S.label → ℝ)
    (a : Option (Option (Fin d.n))) (t : Fin n) (x y : S.label) :=
  match a with
  | none => ∀ z ∈ W₀ t x y, x ≠ z → Partner S c (W₀ t x y) x z ∧ arm S x z ≤ b t x y
  | some none => ∃ H, 0 < H ∧ H ≤ 202*S.d (W₀ t x y) ∧
      (∀ s, Direct S (W₀ t x y) (W₀ s x y) H) ∧ b t x y ≤ H
  | some (some l) => ∃ U H, ArmTest S (W₀ t x y) x U H ∧ (∀ s, Across S (W₀ t x y) (W₀ s x y) U H) ∧
      b t x y ≤ H ∧ d.cell U = l

def many (q : ℕ) := Fintype.card (Option (Option (Fin d.n)))*q + 1
def cost (q : ℕ) := 2*Fintype.card (Option (Option (Fin d.n)))^d.many q

theorem cover (p : Reserved S F W₀ c δ B A K R) (b : Fin n → S.label → S.label → ℝ)
    (lim : b = lowCap S W₀ B ∨ b = highCap S B)
    (t : Fin n) (e : F x y) : ∃ a, d.tag S c W₀ b a t x y := by
  rcases p.partners e t with h|⟨U,H,u,v,l,r⟩|⟨H,u,m,v,l,r⟩
  · by_cases s : ∀ z ∈ W₀ t x y, x ≠ z → arm S x z ≤ b t x y
    · exact ⟨none,fun z i m => ⟨h z i m,s z i m⟩⟩
    push Not at s
    obtain ⟨z,i,m,g⟩ := s
    have pos : 0 < arm S x z := by
      have m := p.mixed e t
      apply lt_trans _ g
      rcases lim with rfl|rfl
      · exact mul_pos (mul_pos p.bound.pb m.ps) m.pd
      exact mul_pos p.bound.pb m.pw
    exact ⟨some (some (d.cell (ray S x z))),_,_,(p.mixed e t).test i pos (h z i m).cap,
      fun a => AtView.across ((p.mixed e a).ray_other pos) (p.mixed e t).toPose
        (p.mixed e a).toPose pos,g.le,rfl⟩
  · exact ⟨some (some (d.cell U)),U,H,u,v,by rcases lim with rfl|rfl; exact l; exact r,rfl⟩
  exact ⟨some none,H,u,m,v,by rcases lim with rfl|rfl; exact l; exact r⟩

theorem split {W₀ : Table S (d.many q)}
    (p : Reserved S F W₀ c δ B A K R) (b : Fin (d.many q) → S.label → S.label → ℝ)
    (lim : b = lowCap S W₀ B ∨ b = highCap S B)
    (pay : ∀ G, (∀ ⦃x y⦄, G x y → F x y) → ∀ r : Fin q → Fin (d.many q), StrictMono r →
      Reserved S G (pass W₀ r) c δ B A K R →
      (ShortLegs S c G (pass W₀ r) (b ∘ r) ∨
       ∀ ⦃x y⦄, G x y → ∀ ⦃t s⦄, t < s → ∃ H L,
         Long S c (W₀ (r t) x y) (W₀ (r s) x y) x y H L ∧
         b (r t) x y ≤ H ∧ b (r s) x y ≤ L) →
      Price π₀ name G n) :
    Price π₀ name F (n*d.cost q) := by
  refine Price.steps (d.tag S c W₀ b) (Nat.lt_succ_self _) (fun _ _ h t => d.cover p b lim t h) ?_
  intro a w
  let G := fun x y => F x y ∧ ∀ t, d.tag S c W₀ b a (w t) x y
  have sub : ∀ ⦃x y⦄, G x y → F x y := fun _ _ g => g.1
  let r := Count.tail w
  refine pay G sub r r.strictMono (p.take sub r.strictMono) ?_
  cases a with
  | none => exact .inl (fun _ _ g t => g.2 t.succ)
  | some l =>
    right
    intro x y g t s _
    rcases l with _|l
    · obtain ⟨H,i,m,w,h⟩ := g.2 t.succ
      obtain ⟨L,j,o,_,f⟩ := g.2 s.succ
      exact ⟨H,L,(w _).long (p.mixed g.1 _) (p.mixed g.1 _) i m j o,h,f⟩
    obtain ⟨U,H,i,m,h,z⟩ := g.2 t.succ
    obtain ⟨V,L,j,o,f,k⟩ := g.2 s.succ
    exact ⟨H,L,Aligned.long ⟨p.mixed g.1 _,p.mixed g.1 _,p.cap p.capδ g.1 g.1 _ _,
      i,j,m _,o _,(d.close _ _ i.unit.le j.unit.le (z.trans k.symm)).le⟩,h,f⟩

end RayGrid

end
end Voronoi.Chords
