import Voronoi.Exponent.Evidence
import Voronoi.Exponent.MarkFibers

/-!
# Uniform families of colored marks

The property Solved is quantified in the order of the exponent
proof. For fixed graph parameter q it gives a fixed bound on the
number of paid steps. Only then may the depth and the constants in
front of logarithms depend on the branching exponent u.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Budget
open scoped Classical

variable {α β E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q k h a D b : ℕ} {u : ℝ}

variable {χ : Option ℕ}

abbrev ProperSites (χ : Option ℕ) (L : α → Site E) : Prop :=
  match χ with
  | none => Skew L
  | some _ => ∀ i j, i ≠ j → ∀ X, (L i).foot X = (L j).foot X →
      |inner ℝ (L i).u (L j).u| < 1

def Colored.sub {L : α → Site E} {M U : Finset (Finset α)}
    (s : Colored L M k χ) (t : U ⊆ M) : Colored L U k χ where
  center := s.center
  radius := s.radius
  diameter := s.diameter
  color := s.color
  size S hs := s.size S (t hs)
  mark S hs := s.mark S (t hs)
  inj S hs := s.inj S (t hs)
  checks := s.checks.sub t

structure Sample (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : Option ℕ := none) where
  label : Type
  [finite : Fintype label]
  [order : LinearOrder label]
  positive : 1 ≤ Fintype.card label
  L : label → Site E
  sites : ProperSites χ L
  k : ℕ
  pk : 1 ≤ k
  small : k ≤ 2
  M : Finset (Finset label)
  s : Colored L M k χ

attribute [instance] Sample.finite Sample.order

namespace Sample

variable (S : Sample E χ)

theorem skew (S : Sample E) : Skew S.L := S.sites

abbrev n := Fintype.card S.label
abbrev X := S.s.center
abbrev d := S.s.diameter
abbrev r := S.s.radius
abbrev color := S.s.color

theorem size : S.M.card ≤ S.n^4 :=
  Budget.objects_of_size S.s.size S.small le_rfl S.positive

theorem cap (i : Finset S.label) (hi : i ∈ S.M) : i.card ≤ 4 := by
  rw [S.s.size i hi]
  exact Nat.add_le_add_right S.small _

theorem rank_size : (univ : Finset S.label).card ≤ 2^levels S.n := by
  rw [card_univ]
  exact (le_self_pow₀ S.positive (by decide : (4:ℕ) ≠ 0)).trans (levels_large S.n).le

def within (U : Finset (Finset S.label)) (sub : U ⊆ S.M) : Sample E χ :=
  { S with M := U, s := S.s.sub sub }

noncomputable def piece (f : Finset S.label → β) (i : Finset S.label) : Sample E χ :=
  S.within (fiber S.M f i) (filter_subset _ _)

theorem inside {f : Finset S.label → β} {i j : Finset S.label} :
    j ∈ (S.piece f i).M ↔ j ∈ S.M ∧ f j = f i := mem_fiber

def Pays (q b : ℕ) (u : ℝ) (h a D : ℕ) : Prop :=
  HasProgram univ (occurrences S.M) q h (a*levels S.n) (branch S.n u D) (a*levels S.n) b

theorem pays_grow {b' h' a' D' : ℕ} (p : S.Pays q b u h a D)
    (pb : b ≤ b') (ph : h ≤ h') (pa : a ≤ a') (pd : D ≤ D') :
    S.Pays q b' u h' a' D' :=
  p.grow ph (Nat.mul_le_mul_right _ pa)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 pd)) 1)
    (Nat.mul_le_mul_right _ pa) pb

end Sample

/-- A new placement of the same labels and marks is allowed in a
child, for instance after translating the origin. -/
def Represents (P : Sample E χ → Prop) (S : Sample E χ) : Prop :=
  ∃ (L : S.label → Site E) (sk : ProperSites χ L) (s : Colored L S.M S.k χ),
    P { S with L := L, sites := sk, s := s }

theorem represents {P : Sample E χ → Prop} {S : Sample E χ} (p : P S) : Represents P S :=
  ⟨S.L,S.sites,S.s,p⟩

def Solved (P : Sample E → Prop) (q : ℕ) : Prop :=
  ∃ b : ℕ, ∀ u : ℝ, 0 < u → ∃ h a D : ℕ, 0 < D ∧
    ∀ S : Sample E, P S → S.Pays q b u h a D

namespace Solved

variable {P Q : Sample E → Prop}

theorem apply_rep {S : Sample E} (solve : ∀ T : Sample E, P T → T.Pays q b u h a D)
    (s : Represents P S) : S.Pays q b u h a D := by
  obtain ⟨L,sk,t,p⟩ := s
  exact solve { S with L := L, sites := sk, s := t } p

theorem mono (solve : Solved Q q) (sub : ∀ S, P S → Q S) : Solved P q := by
  obtain ⟨b,t⟩ := solve
  refine ⟨b,?_⟩
  intro u pu
  obtain ⟨h,a,D,d,s⟩ := t u pu
  exact ⟨h,a,D,d,fun S p => s S (sub S p)⟩

theorem either (s : Solved P q) (t : Solved Q q) : Solved (fun S => P S ∨ Q S) q := by
  obtain ⟨b,a⟩ := s
  obtain ⟨c,e⟩ := t
  refine ⟨b+c,?_⟩
  intro u pu
  obtain ⟨h,m,D,d,w⟩ := a u pu
  obtain ⟨k,l,F,f,v⟩ := e u pu
  refine ⟨h+k,m+l,D+F,by omega,?_⟩
  intro S p
  rcases p with p|p
  · exact S.pays_grow (w _ p) (by omega) (by omega) (by omega) (by omega)
  · exact S.pays_grow (v _ p) (by omega) (by omega) (by omega) (by omega)

theorem to_tests (all : ∀ q : ℕ, 0 < q → Solved (E:=E) (fun _ => True) q) :
    Tests E := by
  intro q pos
  obtain ⟨b,t⟩ := all q pos
  refine ⟨b,?_⟩
  intro u pu
  obtain ⟨h,m,D,_,w⟩ := t u pu
  obtain ⟨C,c,le⟩ := Budget.allowance pu h m D
  refine ⟨h,1,C,c,?_⟩
  intro α ft ord n L sk k pk small M s
  let S : Sample E := ⟨α,n,L,sk,k,pk,small,M,s⟩
  obtain ⟨ν,κ,T,r,z⟩ := w S trivial
  exact ⟨ν,κ,T,_,_,_,le _ n,r,z⟩

end Solved
end Voronoi.Exponent.Nearest
