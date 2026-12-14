import Voronoi.LinearSlice.Paths

/-!
# For each edge and each small test only finitely many layers are last visits
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}

open Finset

/-- Conditions along the returning path are recorded at the actual center. -/
def word (f : View) (A : α → Site R3) (i j : α) (X : R3) (c : α) :=
  bits f (A c) ((A i).foot X) ((A j).foot X)

def track (f : View) (A : α → Site R3) (V : Finset α) (s : α → Bool)
    (i j : α) (X : R3) := {Y | Test f A V s i j (word f A i j X) Y}

def Paths (n : ℕ) :=
  ∀ {α : Type} (f : View) (A : α → Site R3) (V : Finset α) (s : α → Bool) (i j : α),
    V.card ≤ 4 → ∃ code : R3 → Fin n, ∀ X Y, Win A V s i j X → code X = code Y →
      JoinedIn (track f A V s i j X) X Y

theorem finite_paths : ∃ n, Paths n := by
  obtain ⟨m,_,p⟩ := paths
  refine ⟨(Fintype.card Bits)^4*m,?_⟩
  intro α f A V s i j small
  let mask (r : V → Bits) (v : α) := if h : v ∈ V then r ⟨v,h⟩ else (false,false,false)
  let r (X : R3) (k : V) := word f A i j X k.val
  have eq (X : R3) (k) (a : k ∈ V) : mask (r X) k = word f A i j X k := by
    simp [mask,a,r]
  let input (u : V → Bits) : Input := ⟨⟨⟨α,V,small,A,i,j⟩,s⟩,f,mask u⟩
  choose t g using fun u => p (input u)
  let T := (V → Bits) × Fin m
  have cap : Fintype.card T ≤ (Fintype.card Bits)^4*m := by
    simp only [T,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)
  let e (X : R3) : T := (r X,t (r X) X)
  refine ⟨fun X => Fin.castLE cap (Fintype.equivFin T (e X)),?_⟩
  intro X Y w c
  have h : e X = e Y := (Fintype.equivFin T).injective (Fin.castLE_injective cap c)
  have a : r X = r Y := congrArg Prod.fst h
  have b : t (r X) X = t (r Y) Y := congrArg Prod.snd h
  rw [← a] at b
  refine (g (r X) X Y ⟨w,?_⟩ b).mono ?_
  · intro k hk
    change holds f (A k) ((A i).foot X) ((A j).foot X) (mask (r X) k)
    rw [eq X k hk]
    exact bits_true f (A k) ((A i).foot X) ((A j).foot X)
  · intro Z hZ
    refine ⟨hZ.1,fun k hk => ?_⟩
    rw [← eq X k hk]
    exact hZ.2 k hk

theorem filtered (p : Paths n) (small : V.card ≤ 4) (f : View) (x : Fin b → R3)
    {P : Fin b → Prop} (w : ∀ t, P t → Win A V s i j (x t)) :
    Usually n (fun t => P t → ∃ u, t < u ∧ P u ∧ JoinedIn (track f A V s i j (x t)) (x t) (x u)) := by
  obtain ⟨c,m⟩ := p f A V s i j small
  unfold Usually
  refine le_trans (card_le_card_of_injOn (c ∘ x) (t:=univ) (fun _ _ => mem_univ _) ?_)
    (by simp)
  intro a ha b hb e
  simp only [Finset.mem_coe,mem_filter,Classical.not_imp] at ha hb
  rcases lt_trichotomy a b with l|l|l
  · exact (ha.2.2 ⟨b,l,hb.2.1,m _ _ (w a ha.2.1) e⟩).elim
  · exact l
  · exact (hb.2.2 ⟨a,l,ha.2.1,m _ _ (w b hb.2.1) e.symm⟩).elim
theorem returns (p : Paths n) (small : V.card ≤ 4) (f : View) (x : Fin b → R3)
    (w : ∀ t, Win A V s i j (x t)) :
    Usually n (fun t => ∃ u, t < u ∧ JoinedIn (track f A V s i j (x t)) (x t) (x u)) := by
  simpa only [true_implies,true_and] using filtered p small f x (P:=fun _ => True) (fun t _ => w t)

end
end Voronoi.LinearSlice
