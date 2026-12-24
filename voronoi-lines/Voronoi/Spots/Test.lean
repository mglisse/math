import Voronoi.Spots.Greedy

/-!
# Keeping the prescribed witnesses in a colored test
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α]
variable {L : α → Site R3} {M U V : Finset (Finset α)} {X : Finset α → R3}
variable {i j : Finset α} {ε : ℝ} {a b k n r : ℕ} {e : α × α}


def cloud (L : α → Site R3) (X : Finset α → R3) (i : Finset α) :=
  i.image fun x => (L x).foot (X i)

/-- The union of the three balls of relative radius ε around the
contacts of the row. -/
def halo (L : α → Site R3) (X : Finset α → R3) (ε : ℝ) (i : Finset α) : Set R3 :=
  {z | ∃ v ∈ cloud L X i, dist z v ≤ ε * Spatial.width (cloud L X i)}

def ordered (e : α × α) : α × α := if e.1 < e.2 then e else e.swap

def Test (ε : ℝ) (u : ℕ → ℕ) :=
  ∀ S : Sample R3, (∀ i ∈ S.M, i.card = 3) →
    ∃ H : Finset ((S.label × S.label) × R3),
      H.card ≤ (support S.M).card * u (levels S.n) ∧ Good S S.M (points S) ε H

theorem prescribe {u : ℕ → ℕ} (p : 1 ≤ Fintype.card α) (sk : Skew L)
    (test : Test ε u) (s : Colored L U 1) (w : ∀ i ∈ U, Exact L i (X i))
    {f : Finset α → α × α} (g : ∀ i ∈ U, f i ∈ two i) :
    ∃ H : Finset ((α × α) × R3),
      H.card ≤ (support U).card * u (levels (Fintype.card α)) ∧
        ∀ i ∈ U, ∃ t ∈ H, ordered t.1 = f i ∧ t.2 ∈ halo L X ε i := by
  choose! r d t using fun i m => (w i m).mark sk (by rw [s.size i m]; decide)
  let c : Colored L U 1 := ⟨X,r,d,s.color,s.size,t,s.inj,trivial⟩
  let S : Sample R3 := ⟨α,p,L,sk,1,le_rfl,by decide,U,c⟩
  obtain ⟨H,h,good⟩ := test S s.size
  refine ⟨H,h,?_⟩
  intro i m
  obtain ⟨hx,hy,l⟩ := mem_two.mp (g _ m)
  obtain ⟨z,_,mem,y,hy,b⟩ := good i m _ hx _ hy l.ne
  have a : z ∈ halo L X ε i := by
    refine ⟨_,mem_image_of_mem (fun j => (L j).foot (X i)) hy,?_⟩
    change dist z (S.Q i y) ≤ ε * Spatial.width (feet S i)
    rwa [exact_width (S:=S) m]
  rcases mem with e|e
  · exact ⟨_,e,if_pos l,a⟩
  exact ⟨_,e,if_neg (not_lt.mpr l.le),a⟩

end
end Voronoi.Spots
