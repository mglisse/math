import Voronoi.Axial.Windows
import Voronoi.Axial.Crossing

/-!
# A bounded test of four labels at separated slopes
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f : Frame R3} {i j k l a b c d : Site R3}
variable {u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}

/-- Capture the order at a central slope when the direction comparison
is stable. This formulation allows coordinates local to the four sites. -/
structure Before (f : Frame R3) (j i : Site R3) (θ η ε : ℝ) : Prop where
  ni : ‖i.u-f.e‖ ≤ η
  nj : ‖j.u-f.e‖ ≤ η
  ti : |inner ℝ i.u f.N| ≤ ε*θ
  tj : |inner ℝ j.u f.N| ≤ ε*θ
  order : f.Stable (i.u-j.u) θ → 0 < view f θ (i.u-j.u)

structure Contest (F : Format) (l₀ z₀ : Fin n → ℝ)
    (f : Frame R3) (a b c d : Site R3) (η ε : ℝ) : Prop where
  windows : Windows F l₀ z₀
  ph : 0 < η
  cap : η ≤ ε
  ab : ∀ k, Before f a b (4*l₀ k) η ε
  ac : ∀ k, Before f a c (4*l₀ k) η ε
  cb : ∀ k, Before f c b (4*l₀ k) η ε
  bd : ∀ k, Before f b d (4*l₀ k) η ε
  cd : ∀ k, Before f c d (4*l₀ k) η ε
  left : ∀ k, ∃ t ∈ Icc (l₀ k) (z₀ k), ∃ r x, Hit f a b c d η ε t r x
  right : ∀ k, ∃ t ∈ Icc (l₀ k) (z₀ k), ∃ r x, Hit f c d b a η ε t r x

/-- Each of the two outer edges controls the directions in its own triple. -/
structure Duel (F : Format) (l₀ z₀ : Fin n → ℝ)
    (f : Frame R3) (a b c d : Site R3) (η ζ ε J : ℝ) : Prop where
  windows : Windows F l₀ z₀
  ph : 0 < η
  cap : η ≤ ε
  ph' : 0 < ζ
  cap' : ζ ≤ ε
  shared : J = 0 → η = ζ
  ab : ∀ k, Before f a b (4*l₀ k) η ε
  ac : ∀ k, Before f a c (4*l₀ k) η ε
  cb : ∀ k, Before f c b (4*l₀ k) η ε
  cb' : ∀ k, Before f c b (4*l₀ k) ζ ε
  bd : ∀ k, Before f b d (4*l₀ k) ζ ε
  cd : ∀ k, Before f c d (4*l₀ k) ζ ε
  left : ∀ k, ∃ t ∈ Icc (l₀ k) (z₀ k), ∃ r x, Hit f a b c d η ε t r x ∧ Limit J η ε t r x
  right : ∀ k, ∃ t ∈ Icc (l₀ k) (z₀ k), ∃ r x, Hit f c d b a ζ ε t r x ∧ Limit J ζ ε t r x

theorem Duel.impossible {ζ : ℝ} (H : Duel F l₀ z₀ f a b c d η ζ ε J)
    (T : Scale F.constant K M ε δ α) (many : F.count ≤ n) : False := by
  let I := H.windows
  obtain ⟨S,hs,ab⟩ := I.choose J H.ph H.cap T.inner f a b c d
  obtain ⟨R,hr,cd⟩ := I.choose J H.ph' H.cap' T.inner f c d b a
  obtain ⟨A,ha,left⟩ := control_cuts f b a c a
  obtain ⟨B,hb,right⟩ := control_cuts f d b d c
  let V : Finset (Site R3) := {a,b,c,d}
  have small : V.card ≤ 9*0+6 := by
    have d₀ := Finset.card_insert_le c ({d} : Finset (Site R3))
    have v := Finset.card_insert_le b ({c,d} : Finset (Site R3))
    have w := Finset.card_insert_le a ({b,c,d} : Finset (Site R3))
    simp only [Finset.card_singleton] at d₀
    unfold V
    omega
  let U := (S ∪ R) ∪ (A ∪ B)
  have bound : U.card ≤ F.m+F.m+6 := by
    have a₀ := Finset.card_union_le S R
    have b₀ := Finset.card_union_le A B
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (a₀.trans (Nat.add_le_add hs hr))
      (b₀.trans (Nat.add_le_add ha hb)))
  obtain ⟨k,free,dir,off⟩ := I.toSpans.choose small many f id (fun _ _ => U) (fun _ _ => bound)
  have no (t) (ht : t ∈ Icc (l₀ k) (z₀ k)) : t ∉ U := free a (by simp [V]) a (by simp [V]) t ht
  have arr {η : ℝ} {i j : Site R3} (v : Before f j i (4*l₀ k) η ε) (hi : i ∈ V) (hj : j ∈ V) :
      Arrow f i j (4*l₀ k) η ε := by
    have pos := I.pos k
    have u {t} (ht : t ∈ Icc (4*l₀ k/4) (4*(4*l₀ k))) := dir i hi j hj t (I.large k ht)
    exact ⟨v.ni,v.nj,v.ti,v.tj,fun _ ht => u ht,fun t ht => off i hi j hj t (I.large k ht),
      v.order (u ⟨by linarith only [pos],by linarith only [pos]⟩)⟩
  have va : a ∈ V := by simp [V]
  have vb : b ∈ V := by simp [V]
  have vc : c ∈ V := by simp [V]
  have vd : d ∈ V := by simp [V]
  have no₁ : ∀ t ∈ Icc (l₀ k) (z₀ k), t ∉ S ∧ t ∉ R ∧ t ∉ A ∧ t ∉ B := by
    intro t ht
    simpa only [U,Finset.mem_union,not_or,and_assoc] using no t ht
  obtain ⟨_,_,p,lf⟩ := ab k (fun t ht => (no₁ t ht).1) (H.left k)
  obtain ⟨_,_,q,lg⟩ := cd k (fun t ht => (no₁ t ht).2.1) (H.right k)
  exact crossing T p q lf lg H.shared (arr (H.ab k) vb va) (arr (H.ac k) vc va) (arr (H.cb k) vb vc)
    (arr (H.cb' k) vb vc) (arr (H.bd k) vd vb) (arr (H.cd k) vd vc)
    (I.control (k:=k) (fun t ht => (no₁ t ht).2.2.1) left)
    (I.control (k:=k) (fun t ht => (no₁ t ht).2.2.2) right)

theorem Contest.impossible (H : Contest F l₀ z₀ f a b c d η ε)
    (T : Scale F.constant K M ε δ α) (many : F.count ≤ n) : False := by
  apply Duel.impossible (f:=f) (l₀:=l₀) (z₀:=z₀) (a:=a) (b:=b) (c:=c) (d:=d)
    (η:=η) (ζ:=η) (J:=0) _ T many
  refine ⟨H.windows,H.ph,H.cap,H.ph,H.cap,fun _ => rfl,H.ab,H.ac,H.cb,H.cb,H.bd,H.cd,?_,?_⟩
  · intro k
    obtain ⟨t,ht,r,x,g⟩ := H.left k
    exact ⟨t,ht,r,x,g,.inl rfl⟩
  · intro k
    obtain ⟨t,ht,r,x,g⟩ := H.right k
    exact ⟨t,ht,r,x,g,.inl rfl⟩

end
end Voronoi.Axial
