import Voronoi.ContactOrder.Count

/-!
# Viewing exact marks as observations with no failed tests
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

def recorded (S : Sample R3) : Sample R3 (some 0) where
  label := S.label
  positive := S.positive
  L := S.L
  sites := fun _ _ n X h => (S.skew.feet n X h).elim
  k := S.k
  pk := S.pk
  small := S.small
  M := S.M
  s := {
    center := S.X
    radius := S.r
    diameter := S.d
    color := S.color
    size := S.s.size
    mark := fun i m =>
      let w := S.s.mark i m
      ⟨fun _ h => w.wins.win h,w.pos,w.cap,w.radius,w.spread,w.attained⟩
    inj := S.s.inj
    checks := by
      refine ⟨fun _ _ _ _ _ _ n => S.skew.feet n _,?_,?_⟩
      · exact fun _ a _ c w _ _ _ _ _ _ _ => S.center_inj a c w
      intro V
      refine ⟨∅,Nat.zero_le _,?_⟩
      intro i m _ x a y b ne _ _ h
      refine ⟨0,by simp,?_⟩
      intro z u d f e
      exact ((S.s.pair m a b ne).2.2 z (h _ u) d f |>.ne e).elim }

def asRecord {S : Sample R3} (P : ListData S b K) : ListData (recorded S) b K :=
  ⟨P.A,P.base,P.next⟩

theorem Test.exact_case {B : (ℕ → ℕ) → Prop} (t : Test (some 0) B) : Test none B := by
  intro L
  obtain ⟨b,K,f,p,g,l,w⟩ := t L
  refine ⟨b,K,f,p,g,l,?_⟩
  intro S H P v
  apply w (P:=asRecord P)
  exact ⟨v.band,v.copies,fun _ m => ⟨(v.core _ m).mem,(v.core _ m).left,
      (v.core _ m).right,(v.core _ m).ne⟩,
    fun _ m k => ⟨(v.outer _ m k).mem,(v.outer _ m k).left,(v.outer _ m k).right,
      (v.outer _ m k).ne⟩,v.adjacent,v.length⟩

end
end Voronoi.ContactOrder
