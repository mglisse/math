import Voronoi.Axial.Observation

/-!
# Alternation in a global order with an origin chosen per test
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f g : Frame R3} {i j k l a b c d : Site R3}
variable {O P Q u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {W : Finset (Site R3)}

structure Settings (F : Format) (δ : ℝ) : Prop where
  pos : 0 < δ
  scales : ∃ K M D α, Scale F.constant K M (1000*δ) D α

theorem Settings.tiny (T : Settings F δ) : δ ≤ tol := by
  obtain ⟨_,_,_,_,s⟩ := T.scales
  linarith only [s.inner,T.pos]

theorem settings (F : Format) : ∃ δ, Settings F δ := by
  obtain ⟨K,M,D,α,ε,p,h⟩ := scales F.big
  exact ⟨ε/1000,⟨by positivity,⟨K,M,D,α,h _ (by positivity) (by linarith only [p])⟩⟩⟩

/-- Only u-components in the global frame enter the weak orders.
No comparison line or point of reference is fixed across tests. -/
theorem alternation (T : Settings F δ) (I : Windows F l₀ z₀) (many : F.count ≤ n)
    (ma : a ∈ W) (mb : b ∈ W) (mc : c ∈ W) (md : d ∈ W)
    (ab : a.u ≠ b.u) (ac : a.u ≠ c.u) (cb : c.u ≠ b.u) (bd : b.u ≠ d.u) (cd : c.u ≠ d.u)
    (cap : ∀ i ∈ W, ‖i.u-f.e‖ ≤ δ)
    (tilt : ∀ k, ∀ i ∈ W, |inner ℝ i.u f.N| ≤ δ*(4*l₀ k))
    (ord : ∀ k, view f (4*l₀ k) a.u ≤ view f (4*l₀ k) c.u ∧
      view f (4*l₀ k) c.u ≤ view f (4*l₀ k) b.u ∧ view f (4*l₀ k) b.u ≤ view f (4*l₀ k) d.u)
    (left : ∀ k, ∃ P, Match W f a b c d δ (l₀ k) (z₀ k) P)
    (right : ∀ k, ∃ P, Match W f c d a b δ (l₀ k) (z₀ k) P) : False := by
  choose P hP using left
  choose Q hQ using right
  have pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) many
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  let A (x : Fin n × Bool) := if x.2 then P x.1 else Q x.1
  have close (x) : Near W (A x).Q (δ*(A x).r*(A x).t) := by
    rcases x with ⟨k,_|_⟩
    · exact (hQ k).near
    · exact (hP k).near
  obtain ⟨O,base⟩ := choose_origin close
  obtain ⟨g,η,B,u,v⟩ := make_bundle f ma mb ab T.pos T.tiny cap
  have scale (k) : Tilt f g (4*l₀ k) δ :=
    v _ (by linarith only [I.pos k]) (by linarith only [I.pos k,I.size k]) (tilt k _ ma)
  have size : η ≤ 1000*δ := by linarith only [u,T.pos]
  have bef (k) {i j : Site R3} (hi : i ∈ W) (hj : j ∈ W) (ne : i.u ≠ j.u)
      (le : view f (4*l₀ k) i.u ≤ view f (4*l₀ k) j.u) :
      Before g (i.inUnits O 1) (j.inUnits O 1) (4*l₀ k) η (1000*δ) :=
    (scale k).before size (B.near j hj) (B.near i hi) (tilt k j hj) (tilt k i hi) ne.symm le
  have C : Contest F l₀ z₀ g (a.inUnits O 1) (b.inUnits O 1) (c.inUnits O 1) (d.inUnits O 1)
      η (1000*δ) := by
    refine ⟨I,B.pos,size,fun k => bef k ma mb ab ((ord k).1.trans (ord k).2.1),
      fun k => bef k ma mc ac (ord k).1,fun k => bef k mc mb cb (ord k).2.1,
      fun k => bef k mb md bd (ord k).2.2,fun k => bef k mc md cd ((ord k).2.1.trans (ord k).2.2),
      fun k => (hP k).hit ma mb mc md B u (scale k) (base (k,true)),
      fun k => Match.hit (c:=b) (d:=a)
        ⟨(hQ k).ray,(hQ k).start,(hQ k).stop,(hQ k).tie,(hQ k).ld,(hQ k).lc,(hQ k).near⟩
        mc md mb ma B u (scale k) (base (k,false))⟩
  obtain ⟨_,_,_,_,t⟩ := T.scales
  exact C.impossible t many

end
end Voronoi.Axial
