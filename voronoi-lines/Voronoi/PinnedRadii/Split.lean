import Voronoi.PinnedRadii.Legs

/-!
# The information retained on a single edge
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {D L : ℝ}
variable {I J : Fin n → Finset S.label} {g₀ : RayGrid}

/-- We use the existing estimates for runs on the one-edge graph. No
choice of a representative for parallel graph edges is needed. -/
def solo (x y : S.label) : S.label → S.label → Prop := fun u v => u = x ∧ v = y

theorem here (x y : S.label) : solo (S:=S) x y x y := ⟨rfl,rfl⟩

def row (S : Sample R3 χ) (I : Fin n → Finset S.label) : Chords.Table S n := fun i _ _ => I i

abbrev Prepared (S : Sample R3 χ) (c B A K R : ℝ) (x y : S.label) (I : Fin n → Finset S.label) :=
  Reserved S (solo (S:=S) x y) (row S I) c 1 B A K R

def Status (S : Sample R3 χ) (c B : ℝ) (x y : S.label) (I : Fin n → Finset S.label)
    (mode : Option Bool) :=
  let F := solo (S:=S) x y
  let W := row S I
  match mode with
  | none => Above S F W c ∧ ShortLegs S c F W (highCap S B)
  | some a => Below S F W c ∧
    if a then ∀ i j, i < j → c*S.d (I i) ≤ 1000000000000*slope S x y*S.d (I j)
    else ShortLegs S c F W (lowCap S W B)

theorem low_case (g : RayGrid) {I : Fin (g.many q) → Finset S.label}
    (p : Prepared S c B A K R x y I) (h : Below S (solo (S:=S) x y) (row S I) c) :
    ∃ r : Fin (q+1) ↪o Fin (g.many q), ∃ a : Bool, Status S c B x y (I ∘ r) (some a) := by
  have e := here (S:=S) x y
  obtain ⟨r,l|l⟩ := extract g p (lowCap S (row S I) B) (.inl rfl) e
    (Nat.lt_succ_self _ : Fintype.card (Option (Option (Fin g.n)))*q < g.many q)
  · refine ⟨r,false,h.take (fun _ _ w => w) r,?_⟩
    change ShortLegs _ _ _ _ _
    rintro u v ⟨rfl,rfl⟩ i
    exact l i
  refine ⟨r,true,h.take (fun _ _ w => w) r,?_⟩
  change ∀ i j, i < j → _
  intro i j k
  obtain ⟨H,L,t,u,v⟩ := l i j
  exact t.escape (p.pair_lo h e e (r.strictMono k)) p.bound.long u v

theorem high_case (g : RayGrid) {I : Fin (g.many (q+1)) → Finset S.label}
    (p : Prepared S c B A K R x y I) (h : Above S (solo (S:=S) x y) (row S I) c) :
    ∃ r : Fin (q+1+1) ↪o Fin (g.many (q+1)), Status S c B x y (I ∘ r) none := by
  have e := here (S:=S) x y
  obtain ⟨r,l|l⟩ := extract g p (highCap S B) (.inr rfl) e
    (Nat.lt_succ_self _ : Fintype.card (Option (Option (Fin g.n)))*(q+1) < g.many (q+1))
  · refine ⟨r,h.take (fun _ _ w => w) r,?_⟩
    rintro u v ⟨rfl,rfl⟩ i
    exact l i
  obtain ⟨H,L,t,u,v⟩ := l 0 (Fin.last _)
  have f := r.strictMono (Fin.succ_pos (Fin.last q))
  exact (t.impossible (p.pair_hi h e f) p.bound.long (p.small e e _).1 u v).elim

end
end Voronoi.PinnedRadii
