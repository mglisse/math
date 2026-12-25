import Voronoi.OrderedLayers.Lists

/-!
# Freezing the orders with a cost exponential in the number of words
-/

namespace Voronoi.OrderedLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {p t : ℕ} {L : Finset (Finset ι)} {v : α → β}

def lossAt (b d p : ℕ) := 2 * blockSize b d ^ p

theorem freeze (s : Few V E W D c p) (u : W.card ≤ b)
    (l : 4*t < W.card) (z : lossAt b d p * vertices V E < E.card)
    (pos : 0 < d) :
    ∃ (F : Finset α) (U : Bool → α → Finset α) (J : Finset ι) (P : α → α → Prop),
      Refines V E U F ∧ J ⊆ W ∧ t < J.card ∧ Agrees U F J D P ∧
        d * vertices U F < F.card := by
  have large : 1 < blockSize b d := by
    have e : 0 < words b * d := by unfold words; positivity
    unfold blockSize
    omega
  obtain ⟨G,y,U,q,g⟩ := FixedOrder.keep V (fun a => pick s large a) z
  have w : ∀ a, Named (V a) E G (sameAs c D a) W (U a) :=
    fun a _ h => ⟨(q a h).1,(q a h).2.1,(q a h).2.2.2⟩
  rw [Nat.mul_assoc] at g
  obtain ⟨F,v,e,L,r⟩ := Homogeneous.select w y u g
  obtain ⟨I,h,k,j,m,f⟩ := matched L l
  exact ⟨F,U,I,earlier (D j),copies r,h,k,frozen r h m f,
    (Nat.mul_le_mul_left d (vertices_mono U v)).trans_lt e⟩

theorem price (b r p : ℕ) :
    lossAt b (FixedOrder.charge r) p = 2^(1+(2*b+(r+1)*916+7)*p) := by
  have w : blockSize b (FixedOrder.charge r) = 2^(2*b+(r+1)*916+7) := by
    unfold blockSize words FixedOrder.charge
    rw [show 4 = 2^2 by decide,← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  rw [lossAt,w,pow_add _ 1, pow_one, pow_mul]

end
end Voronoi.OrderedLayers
