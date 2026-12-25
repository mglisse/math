import Voronoi.PinnedRadii.Split

/-!
# Encoding the edge decisions by finitely many colors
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

def steps (n : ℕ) := 3*n+1+1

def count (g : RayGrid) (n : ℕ) := 2*g.many (3*n+1)+1

abbrev Color (g : RayGrid) (n : ℕ) :=
  (Fin (steps n) → Fin (count g n)) × (Option Bool) × Fin g.n

def Coded (g : RayGrid) (n : ℕ) (S : Sample R3 χ) (c B : ℝ)
    (x y : S.label) (I : Fin (count g n) → Finset S.label) (m : Color g n) :=
  StrictMono m.1 ∧ Status S c B x y (I ∘ m.1) m.2.1 ∧ g.cell (axis S x y) = m.2.2

theorem encode (g : RayGrid) {I : Fin (count g n) → Finset S.label}
    (p : Prepared S c B A K R x y I) : ∃ m, Coded g n S c B x y I m := by
  let k := g.many (3*n+1)
  have e := here (S:=S) x y
  by_cases a : Lower S (row S I) x y
  · have s := later_below (n:=k) (G:=solo (S:=S) x y) p (fun _ _ h => h)
      (by rintro _ _ ⟨rfl,rfl⟩; exact a)
    obtain ⟨r,b,u⟩ := low_case (q:=3*n+1) g (I:=I ∘ late k)
      (p.take (fun _ _ h => h) (mono_late k)) s
    exact ⟨⟨late k ∘ r,some b,g.cell (axis S x y)⟩,(mono_late k).comp r.strictMono,u,rfl⟩
  have s := earlier_above (n:=k) (G:=solo (S:=S) x y) p (fun _ _ h => h)
    (by rintro _ _ ⟨rfl,rfl⟩; exact a)
  have t : StrictMono (early k) := mono_part _
  obtain ⟨r,u⟩ := high_case (q:=3*n) g (I:=I ∘ early k)
    (p.take (fun _ _ h => h) t) s
  exact ⟨⟨early k ∘ r,none,g.cell (axis S x y)⟩,t.comp r.strictMono,u,rfl⟩

def pos (i : Fin n) : Fin (steps n) := ⟨3*i.val+1,by unfold steps; omega⟩
def prev (i : Fin n) : Fin (steps n) := ⟨3*i.val,by unfold steps; omega⟩
def next₁ (i : Fin n) : Fin (steps n) := ⟨3*i.val+2,by unfold steps; omega⟩
def next₂ (i : Fin n) : Fin (steps n) := ⟨3*i.val+3,by unfold steps; omega⟩

theorem before (i : Fin n) : prev i < pos i := Fin.lt_def.mpr (Nat.lt_succ_self _)
theorem more (i : Fin n) : pos i < next₁ i := Fin.lt_def.mpr (Nat.lt_succ_self _)
theorem two (i : Fin n) : next₁ i < next₂ i := Fin.lt_def.mpr (Nat.lt_succ_self _)

theorem between {i j : Fin n} (l : i < j) : next₁ i < prev j :=
  Fin.lt_def.mpr (by simp only [prev,next₁]; omega)

theorem increasing : StrictMono (pos (n:=n)) :=
  fun i j l => (more i).trans ((between l).trans (before j))

end
end Voronoi.PinnedRadii
