import Voronoi.Falling.RootBlocks

/-!
# Combining the root test with the normal order
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def Roots (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h w, Root S c ε η J a t h w ∧
    ∀ I (b : I ⊆ S.M), OneBand I w → I.Nonempty →
      ∃ D T U, (∀ i ∈ I, w i = D) ∧
        Travel.Range (P.atQ (levels S.n)) (S.within I b) T D U

theorem roots (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Roots P c ε η J) := by
  obtain ⟨n,ax⟩ := Plateaus.axes (χ:=χ) p.pos ε J
  obtain ⟨r,col⟩ := coloring (χ:=χ) p.pe
  obtain ⟨m,f,s,d⟩ := Scales.run P p.pos low ε η J (total n r)
  obtain ⟨M,u⟩ := spacing 2 p.pe
  obtain ⟨l,b,g,sl,travel⟩ := Travel.schedule V P
  refine Ribbon.spatial_radius R3 V (a:=steps V (rootSteps m)) (b:=b) (m:=l) (R:=M)
    (price_slow V (rootFee_slow m s)) sl ?_
  rintro S ⟨a,t,h,w,v,leaf⟩
  have gauge : Gauge S id w :=
    ⟨fun _ h => v.size_pos h,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (v.below _ h)⟩
  refine ⟨id,w,⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩,?_⟩
  · intro i _ x _ I sub fit A
    refine ((v.shift (S.Q i x)).sub sub).blocks V _ d ax col u ?_ A
    intro j hj y hy
    change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
    rw [Bundle.translated_foot,← dist_eq_norm]
    exact fit _ hj _ hy
  intro I sub O band fit
  rcases I.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => 0,fun _ e => (notMem_empty _ e).elim,
      fun _ l ne => (ne.mono l).ne_empty rfl |>.elim⟩
  obtain ⟨D,T,U,eq,r⟩ := leaf I sub band ne
  refine Travel.Range.cover P (S.within I sub) r travel (O:=O) ?_
  intro j mj x hx
  rw [← eq _ mj]
  exact fit _ mj _ hx

end
end Voronoi.Falling
