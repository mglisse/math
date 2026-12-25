import Voronoi.NamedPrice.Constant

/-!
# Adding the tests for two classes of pairs
-/

namespace Voronoi.NamedPrice

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {D₀ : DiameterRows.Scheme d}
variable {P : Sample R3 (some d) → Prop} {γ : Type} {name : S.label → S.label → γ}
variable {F F' : S.label × S.label → Prop} {J' : ℕ}

open Compression CoreTable

theorem ForPairs.split (v : ForPairs S name F G h L b J)
    (w : ForPairs S name F' G h L m J')
    (p : ∀ l, F l ∨ F' l) : NamedRows.Bound S name S.d G h L (b+m) (J+J') := by
  intro Z β _ E V T Y size sync r t
  let k := (OrderIso.refl (Fin (b+m))).toOrderEmbedding
  apply ShortCore.split (fun e => F (T.l e))
  · intro U u a
    exact ForPairs.longer v (Nat.le_add_right b m) size (sync.sub u) (r.restrict u k)
      (fun _ z => t _ (u z)) a
  intro U u a
  exact ForPairs.longer w (Nat.le_add_left m b) size (sync.sub u) (r.restrict u k)
    (fun _ z => t _ (u z)) (fun e z => (p _).resolve_left (a e z))

/-- The choice of classes can depend on the sites, the auxiliary
names and the sample. Costs and row counts must be uniform. -/
theorem join (test : ∀ L, ∃ x y u v, Rate .height 0 x ∧ Rate .height 1 y ∧
    Rate .height 0 u ∧ Rate .height 1 v ∧ ∀ h, 0 < x h ∧
    ∀ {S : Sample R3 (some d)}, P S → ∀ {γ : Type} {name : S.label → S.label → γ},
      StarInputs.Keys S name K → ∃ F F', (∀ e, F e ∨ F' e) ∧
        ForPairs S name F G h L (x h) (y h) ∧ ForPairs S name F' G h L (u h) (v h)) :
    Trapped P K G := by
  intro L
  obtain ⟨x,y,u,v,s,t,a,l,q⟩ := test L
  refine ⟨_,_,s.add a,t.add l,fun h => ⟨Nat.add_pos_left (q h).1 _,?_⟩⟩
  intro S w γ name k
  obtain ⟨F,F',p,f,g⟩ := (q h).2 w k
  exact ForPairs.split f g p

end
end Voronoi.NamedPrice
