import Voronoi.Offers.Position

/-!
# The smallest transverse width determines both endpoint choices
-/

namespace Voronoi.Offers

open Finset Exponent Departure Axial Farthest
open scoped Classical
noncomputable section

variable {ι κ : Type} {V : Finset ι} {p : ι → κ} {Z : ι → R3} {r : ι → ℕ}
variable {a b d i j : ι} {x y z : κ} {L : κ → Site R3} {T : κ → R3}
variable {w : κ → κ → ι} {N Q X : R3} {ε δ ρ : ℝ} {C : Departure.Gauge}
variable {n m q : ℕ} {l u : Fin n → ℝ} {G F : κ → κ → Prop}
variable {E : Finset (κ × κ)}
open Height

def Offered (V : Finset ι) (p : ι → κ) (Z : ι → R3) (L : κ → Site R3) (N : R3)
    (x y : κ) (ε : ℝ) (l u : Fin n → ℝ) :=
  ∃ T : κ → R3, (∀ z, z = x ∨ z = y → ∃ i ∈ V, p i = z ∧ Z i = T z) ∧
    ∀ k, Across (V.image p) L T N x y ε (l k) (u k)

structure Chosen (V : Finset ι) (p : ι → κ) (Z : ι → R3) (r : ι → ℕ)
    (L : κ → Site R3) (N : R3) (x y : κ) (ε : ℝ) (l u : Fin n → ℝ)
    (a b : ι) : Prop where
  left : a ∈ V
  right : b ∈ V
  first : p a = x
  last : p b = y
  safe : Safe V p Z r a b
  reverse : Safe V p Z r b a
  across : ∀ k, Across (others V p x y) (L ∘ p) Z N a b ε (l k) (u k)

theorem Offered.select (o : Offered V p Z L N x y ε l u)
    (pr : ∀ i ∈ V, ∀ b, 0 ≤ b → Private p Z V r i b)
    (many : 0 < n) (pos : 0 < ε) :
    ∃ a b, Chosen V p Z r L N x y (2*ε) l u a b := by
  obtain ⟨T,cert,read⟩ := o
  choose X Q v using read
  let width k := ε*‖h N (X k-Q k)‖
  obtain ⟨k,_,least⟩ := (univ : Finset (Fin n)).exists_min_image width
    ⟨⟨0,many⟩,mem_univ _⟩
  have ps : 0 ≤ width k := mul_nonneg pos.le (norm_nonneg _)
  obtain ⟨a,f⟩ := place pr (cert x (.inl rfl)) ps
  obtain ⟨b,g⟩ := place pr (cert y (.inr rfl)) ps
  have d := f.center (v k).1 rfl
  have e := g.center (v k).1.flip rfl
  refine ⟨a,b,f.mem,g.mem,f.label,g.label,private_of_close f.first d e,
    private_of_close g.first e d,?_⟩
  intro j
  exact ⟨X j,Q j,replace (v j).1 f g (least j (mem_univ j)) pos,(v j).2⟩

end
end Voronoi.Offers
