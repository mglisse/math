import Voronoi.RisingRows.Selection

/-!
# Strict inequalities on a sequence of rows
-/

namespace Voronoi.RisingRows

open Finset Exponent Exponent.Count Exponent.Nearest HeightPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {a : ℝ} {h : Roof} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

/-- The center is above both contacts. The contacts are on opposite
sides of a fixed station. The same ceiling and station apply to every edge. -/
structure Inside (f : Frame E) (a : ℝ) (h : Roof) (X P Q : E) : Prop where
  left : a < inner ℝ P f.e
  right : inner ℝ Q f.e < a
  lowLeft : inner ℝ P f.N < h.line a (inner ℝ P f.e)
  lowRight : inner ℝ Q f.N < h.line (-a) (-inner ℝ Q f.e)
  highLeft : h.line a (inner ℝ P f.e) < inner ℝ X f.N
  highRight : h.line (-a) (-inner ℝ Q f.e) < inner ℝ X f.N

theorem Inside.flat {x p q : E} {t : ℝ}
    (l : a < inner ℝ p f.e) (r : inner ℝ q f.e < a)
    (u : inner ℝ p f.N < t) (v : inner ℝ q f.N < t) (w : t < inner ℝ x f.N) :
    Inside f a (Roof.flat t) x p q := by
  refine ⟨l,r,?_,?_,?_,?_⟩ <;> simp only [Roof.line,Roof.flat,zero_mul,add_zero] <;> assumption

structure Ahead (f : Frame E) (X P Q Y R U : E) : Prop where
  rise : inner ℝ X f.N < inner ℝ Y f.N
  advance : inner ℝ P f.e < inner ℝ R f.e
  retreat : -inner ℝ Q f.e < -inner ℝ U f.e

structure Rows (f : Frame E) (a : ℝ) (h : Roof) (X P Q : Fin n → ι → E) : Prop where
  inside : ∀ i e, Inside f a h (X i e) (P i e) (Q i e)
  ahead : ∀ i j, i < j → ∀ e w, Ahead f (X i e) (P i e) (Q i e) (X j w) (P j w) (Q j w)

theorem Rows.pick (p : Rows f a h X P Q) (t : Fin m ↪o Fin n) :
    Rows f a h (X ∘ t) (P ∘ t) (Q ∘ t) :=
  ⟨fun i => p.inside (t i),fun i j l => p.ahead (t i) (t j) (t.strictMono l)⟩

theorem limit [Fintype ι] [Nonempty ι] (v : Fin n → ι → ℝ)
    (ahead : ∀ i j, i < j → ∀ e w, v i e < v j w) :
    ∃ b : Fin n → ℝ, (∀ i e, b i ≤ v i e) ∧ (∀ i j, i < j → ∀ e, v i e < b j) := by
  choose t _ low using fun i => exists_min_image univ (v i) univ_nonempty
  exact ⟨fun i => v i (t i),fun i e => low i e (mem_univ e),fun i j l e => ahead i j l e _⟩

theorem bound [Fintype ι] (v : Fin n → ι → ℝ) : ∃ t, ∀ i e, v i e < t := by
  obtain ⟨r,h⟩ := (Set.finite_range (Function.uncurry v)).bddAbove
  exact ⟨r+1,fun i e => lt_of_le_of_lt (h ⟨(i,e),rfl⟩) (lt_add_one r)⟩

end
end Voronoi.RisingRows
