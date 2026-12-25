import Voronoi.SpotLists.Marks
import Voronoi.PathLists.Budget

/-!
# Bounding the events on one contact order
-/

namespace Voronoi.SpotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors Orders.Space Spots Tickets CellLists
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}

def Bound (d h C L : ℕ) :=
  ∀ {S : Sample R3 (some d)} {I : Finset (Finset S.label)} {A : Finset R3} {ε F}
    {l : Layout A I (feet S) ε F} {e : Finset S.label → S.label × S.label},
    levels S.n = h → Uses A l.rank → (∀ i ∈ I, feet S i ⊆ A) →
    (∀ i ∈ I, S.Hit i (e i).1 (e i).2) → CellLists.Ready I l.left l.right e (fun _ => ()) C L

theorem expense (pk : Spatial.Packing R3 (16^4+2) D) (k : 1 < K) (big : 1000 ≤ ε*K)
    (p : Spatial.Packing R3 (64*(64*(8*1+2)^4)^4) B)
    (q : Spatial.Packing R3 (64*(64*(8*(1*(16*K))+2)^4)^4) m)
    (test : RadialMoves.Test d (B*2) h b J ε) :
    let C := FourthGrid.fee B m (SpotMoves.length D (b+1)) h
    Bound d h C (C*J) := by
  intro C
  unfold Bound
  intro S I A δ F l e eq z sub hit I₁ j v ι _ _ _ t c
  obtain ⟨u,mem,ord,a⟩ := rank z sub j c
  obtain ⟨r,y⟩ := marks sub hit j v c a
  obtain ⟨f,s,g,w,u₀⟩ := z
  have sm : Fintype.card S.label ≤ 2^h := by rw [←eq,← card_univ]; exact S.rank_size
  have cc : Fintype.card ι ≤ 2^h := by
    rw [←eq]
    exact c.size.trans ((card_le_card (j.trans (fun i h => (hit i h).mem))).trans (Needle.size S))
  have small := SpotMoves.test (K:=K) y u₀ pk k big test sm cc
  letI : DecidableEq S.label := Classical.typeDecidableEq _
  have pair : ∀ a, (entries I₁ e t a).Nonempty → a ∈ I₁.image e := by
    rintro a ⟨i,m⟩
    obtain ⟨x,h,rfl,_⟩ := mem_entries.mp m
    exact mem_image_of_mem _ h
  have g₁ := SpotGrid.budget u₀ mem ord sm cc pair (by linarith only [k] : 1 ≤ 16*K)
    p q (SpotMoves.many ..) small
  intro X Y l r
  exact (g₁ l r).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left C (PathLists.pairs I₁ e (fun _ => ()))) _)

end
end Voronoi.SpotLists
