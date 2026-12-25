import Voronoi.HeightPaths.Tags

/-!
# Uniform codes across two finite families of lines
-/

namespace Voronoi.HeightPaths

open Finset Exponent Exponent.Mixed CenterSlice Log
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}
variable {n m q b₀ d : ℕ} {S : Set E}

/-- Only the number of labels enters the bound, even if the width
parameters are chosen after seeing all the centers. -/
def Codes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n m : ℕ) :=
  ∀ {α β : Type} [Fintype α] [Fintype β], Fintype.card α ≤ n → Fintype.card β ≤ n →
  ∀ (A : α → Site E) (B : β → Site E) (i : α) (j : β) (f : Frame E) (a b c : ℝ) (h : Roof),
    ∃ tag : E → Fin m, ∀ x y, Window A B i j f a b c h x → tag x = tag y →
      inner ℝ x f.N ≤ inner ℝ y f.N →
      Climb {z | Window A B i j f a b c h z} (fun z => inner ℝ z f.N) x y

theorem codes (n : ℕ) : ∃ m, 1 ≤ m ∧ Codes R3 n m := by
  obtain ⟨m,pos,p⟩ := Params.bound n
  exact ⟨m,pos,fun {α β} _ _ l r A B i j f a b c h =>
    p ⟨⟨α,β,l,r,A,B,i,j⟩,f,a,b,c,h⟩⟩

theorem Codes.together [Fintype α] [Fintype β] (p : Codes E q m)
    (l : Fintype.card α ≤ q) (r : Fintype.card β ≤ q)
    (A : α → Site E) (B : β → Site E) (x : ι → α) (y : ι → β) (f : Frame E) (a b c : ℝ) (h : Roof) :
    ∃ tag : (ι → E) → ι → Fin m, ∀ X Y : ι → E, tag X = tag Y →
      ∀ e, Window A B (x e) (y e) f a b c h (X e) → inner ℝ (X e) f.N ≤ inner ℝ (Y e) f.N →
        Climb {z | Window A B (x e) (y e) f a b c h z} (fun z => inner ℝ z f.N) (X e) (Y e) := by
  choose t w using fun e => p l r A B (x e) (y e) f a b c h
  exact ⟨fun X e => t e (X e),fun X Y eq e g => w e _ _ g (congrFun eq e)⟩

end
end Voronoi.HeightPaths
