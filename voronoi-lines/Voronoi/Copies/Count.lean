import Voronoi.Exposure.Standard
import Voronoi.Copies.Plan
import Voronoi.Guard.Count

/-!
# The common translated diameter test on copies
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

open Short Transverse

variable {S : Sample R3 χ} {R : ℝ} {cost : ℕ → ℕ}

def Assigned (n : ℕ) (R : ℝ) (cost : ℕ → ℕ) (S : Sample R3 χ) :=
  ∃ (β : Type) (_ : Fintype β) (_ : LinearOrder β) (π₀ : β → S.label)
      (name : S.label → S.label → β) (f : Finset S.label → Finset β),
    Names S.M π₀ name f ∧ Trial S π₀ name n R cost

theorem Assigned.sub (t : Assigned n R cost S) {U} (m : U ⊆ S.M) :
    Assigned n R cost (S.within U m) := by
  obtain ⟨β,u,v,p,z,f,h,t⟩ := t
  exact ⟨β,u,v,p,z,f,h.sub m,t.sub m⟩

theorem grouped {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (f : Agreement.Bound j₀ cost) :
    Guard.Bound (χ:=χ) (fun S => Assigned n R cost S ∧ ∃ x g, Places S id S.d x g) (Agreement.Bound j₀) := by
  let b := 2*(V.need+n)+1
  let K := 4000*max 1 R+1
  have large : 4000*max 1 R < K := lt_add_one _
  have pk : 0 < K := by unfold K; positivity
  obtain ⟨D,s⟩ := Spatial.packing (R3 × ℝ) (8*K+2)
  obtain ⟨B,h,pr,pos,leaf⟩ := Width.band_cost V P pv pz
  have pl := ((OneBand.density pv).add f).mul (Agreement.Bound.const (2*2^b))
  have g := Costs.layer (Space.need D b) pr pl
  refine ⟨_,(Agreement.Bound.const B).mul (Costs.fee g),?_⟩
  rintro S ⟨⟨β,u,v,p,z,l,h,t⟩,x,y,a⟩
  refine h.spatial (S.size.trans (levels_large _).le) pk s
    (fun _ m A => t.price V large (Nat.lt_succ_self _) a m A) (pos _) ?_ S.s.size S.small
  intro i hi
  simpa only [pow_zero,mul_one] using leaf _ (S.piece (reprPt id S.d x y) i) rfl (a.leaf hi).1

theorem count {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (f : Agreement.Bound j₀ cost) :
    Guard.Bound (χ:=χ) (Assigned n R cost) (Agreement.Bound j₀) := by
  obtain ⟨D,pack⟩ := Spatial.packing (R3 × ℝ) 4000
  refine (grouped (n:=n) (R:=R) V P pv pz f).partition (D*2+1) ?_
  intro S h
  obtain ⟨u,t⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  obtain ⟨g,c,l,z⟩ := (spacing (ordinary S) x).group pack
  have sub : S.M.image c ⊆ range (D*2+1) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (l i hi)
  refine ⟨ℕ,c,?_,?_⟩
  · convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have s : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨h.sub s,x,g,(ordinary S).sub s,z.restrict i,fun j m => ⟨_,(t j (s m)).1,rfl⟩⟩

end
end Voronoi.Copies
