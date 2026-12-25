import Voronoi.AffinePieces.Crossing

/-!
# Finite lists of possible affine formulas
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

def Represents (t : ι → α → ℝ) (W : Finset α) (f : ι → α → ℕ) (i : ι) (p : Form) :=
  ∀ x ∈ W, value p (t i x) = (f i x : ℝ)

/-- On each good layer a single member of the list works at all observations. -/
def Pieces (t : ι → α → ℝ) (W : Finset α) (n b : ℕ) (f : ι → α → ℕ) :=
  ∃ L : Finset Form, L.card ≤ n ∧ ExceptFor b (fun i => ∃ p ∈ L, Represents t W f i p)

theorem single (p : Form) (u : ∀ i x, x ∈ W → value p (t i x) = (f i x : ℝ)) :
    Pieces t W 1 0 f :=
  ⟨{p},by simp,always fun i => ⟨p,mem_singleton_self _,u i⟩⟩

theorem constant (t : ι → α → ℝ) (W : Finset α) (M : ℕ) :
    Pieces t W 1 0 (fun _ _ => M) :=
  single (0,M) (by simp [value])

theorem Pieces.pair (p : Pieces t W n b f) (q : Pieces t W m h g) :
    ∃ L : Finset (Form × Form), L.card ≤ n*m ∧ ExceptFor (b+h)
      (fun i => ∃ z ∈ L, Represents t W f i z.1 ∧ Represents t W g i z.2) := by
  obtain ⟨U,u,p⟩ := p
  obtain ⟨T,w,q⟩ := q
  refine ⟨U ×ˢ T,by rw [card_product]; exact Nat.mul_le_mul u w,(p.and q).map ?_⟩
  rintro i ⟨⟨x,a,r⟩,⟨y,c,s⟩⟩
  exact ⟨(x,y),mem_product.mpr ⟨a,c⟩,r,s⟩

end
end Voronoi.AffinePieces
