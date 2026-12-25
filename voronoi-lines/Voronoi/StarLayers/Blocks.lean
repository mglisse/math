import Voronoi.StarLayers.Roles

/-!
# Choose groups with one comparison word at each star
-/

namespace Voronoi.StarLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {D : Bool → ι → α → ℕ}
variable {m n h d b k i M r p t : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {A : Bool → α → Finset α} {L : Bool → Finset ι}

def Few (V : Bool → α → β) (E : Finset α) (W : Finset ι) (D : Bool → ι → α → ℕ) (p : ℕ) :=
  ∀ a, OrderedLayers.Few (fun _ => V a) E W (D a) (fun _ => 0) p

def pattern (D : Bool → ι → α → ℕ) (a : Bool) := sameAs (fun _ => 0) (D a) a

theorem keep (q : Few V E W D p) (large : 1 < 4*d)
    (big : 2*(4*d)^p * vertices V E < E.card) :
    ∃ F ⊆ E, ∃ U : Bool → α → Finset α,
      (∀ a, Named (V a) E F (pattern D a) W (U a)) ∧ d * vertices U F < F.card := by
  obtain ⟨F,u,U,s,y,a⟩ := both V (m:=4*d) (N:=(4*d)^p)
    (X:=fun a T => ∃ J, Pattern (pattern D a) W J T)
    (fun a => OrderedLayers.pick (q a) large a)
  refine ⟨F,u,U,fun a _ h => ⟨(s a h).1,(s a h).2.1,(s a h).2.2.2⟩,?_⟩
  rw [Nat.mul_assoc] at big a
  omega

theorem blocks (q : Few V E W D p) (u : W.card ≤ b)
    (z : OrderedLayers.lossAt b d p * vertices V E < E.card) (pos : 0 < d) :
    ∃ F, ∃ U : Bool → α → Finset α, ∃ L, Split V E F (pattern D) W U L ∧
      d * vertices U F < F.card := by
  have large : 1 < 4*(words b*d) := by
    have e : 0 < words b * d := by unfold words; positivity
    omega
  obtain ⟨G,y,U,w,g⟩ := keep q large z
  rw [Nat.mul_assoc] at g
  obtain ⟨F,v,e,L,r⟩ := Homogeneous.select w y u g
  exact ⟨F,U,L,r,(Nat.mul_le_mul_left d (vertices_mono U v)).trans_lt e⟩

end
end Voronoi.StarLayers
