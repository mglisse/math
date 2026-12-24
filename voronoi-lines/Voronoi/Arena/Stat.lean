import Voronoi.Arena.Choice

/-!
# Changing orientation by reversing the order
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {χ : Option ℕ} {S : Sample R3 χ} {a b c d : S.label}
variable {V W : Finset S.label} {Ω : Finset R3}
variable {F : Fin n → S.label → ℝ}

theorem Advice.sub (x : Advice S f l z Ω F) (e : Fin m ↪o Fin n) :
    Advice S f (l ∘ e) (z ∘ e) Ω (F ∘ e) :=
  ⟨x.windows.sub e,x.affine.restrict e,fun _ => x.order _,
    fun j t => x.four (j.trans e) t⟩

theorem Advice.block (x : Advice S f l z Ω F) (t : count χ ≤ n) (y : O ∈ Ω)
    (w : Path S f l z O F a b c d) : False :=
  x.four (OrderIso.refl _).toOrderEmbedding t O y w

def signed (s : ℝ) (F : Fin n → ι → ℝ) := fun k i => s*F k i

theorem signs (h : |s| = 1) : s = 1 ∨ s = -1 := by
  rcases le_total 0 s with b|b
  · exact .inl ((abs_of_nonneg b).symm.trans h)
  rw [abs_of_nonpos b] at h
  exact .inr (by linarith only [h])

theorem one (L : Fin n → ι → ℝ) : signed 1 L = L :=
  funext fun _ => funext fun _ => one_mul _

theorem minus (L : Fin n → ι → ℝ) : signed (-1) L = fun k i => - L k i :=
  funext fun _ => funext fun _ => neg_one_mul _

theorem Advice.sign (x : Advice S f l z Ω F) (h : |s| = 1) :
    AngularCount.AffineOrder (signed s F) := by
  rcases signs h with rfl|rfl
  · rw [one]; exact x.affine
  rw [minus]; exact Axial.reverse_order x.affine

theorem Advice.compare (x : Advice S f l z Ω F) (h : |s| = 1)
    (y : signed s F p a ≤ signed s F p b) :
    s*Axial.stat f S.L l p a ≤ s*Axial.stat f S.L l p b := by
  rcases signs h with rfl|rfl
  · simp only [signed,one_mul] at y ⊢
    exact x.order _ _ _ y
  simp only [signed,neg_one_mul,neg_le_neg_iff] at y ⊢
  exact x.order _ _ _ y

theorem Advice.exclude (x : Advice S f l z Ω F) (h : |s| = 1)
    (t : count χ ≤ n) (y : O ∈ Ω) (w : Path S f l z O (signed s F) a b c d) : False := by
  rcases signs h with rfl|rfl
  · apply x.block (a:=a) (b:=b) (c:=c) (d:=d) t y
    rwa [one] at w
  apply x.block (a:=d) (b:=c) (c:=b) (d:=a) t y
  simpa only [minus,neg_neg] using w.reverse

end
end Voronoi.Arena
