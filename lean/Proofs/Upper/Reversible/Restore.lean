import Proofs.Upper.Reversible.Middle

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

theorem execute (hc : Catalogue G C) (hv : BoundUpdates G b)
    (hk : k ≤ b) (hT : Tour G x.pc T) (he : T.length ≤ k)
    (hw : Walk G x.pc W y.pc) (hw' : W.length ≤ k) (hs : single C ≤ k)
    (hA : Prepared G S x.pc b A) (hE : Prepared (back G) S y.pc b E)
    (hx : Affordable G S x A) (hy : Affordable (back G) S y E)
    (ma : Marks S x A (markFactor b)) (me : Marks S y E (markFactor b))
    (hN : 0 < N) (h : Balance C W x y n) (hn : Enough C n k b N) :
    ∃ w, Run G x w y ∧ w.length ≤ lengthFactor b*N := by
  obtain ⟨a,ha,ha',ha''⟩ := hA.execute hv Nat.zero_lt_one hx (by rw [one_mul];exact ma)
  obtain ⟨c,hr,hc',hc''⟩ := hE.execute (Travel.reverse_update hv)
    Nat.zero_lt_one hy (by rw [one_mul];exact me)
  have hy' := hr.reverse
  rw [back_back] at hy'
  simp only [one_mul] at ha'' hc''
  exact connect hc hv hk hT he hw hw' hs hN h hn hx.1 ha hy' ha' hc'
    (by simpa using hA.length Nat.zero_lt_one)
    (by simpa using hE.length Nat.zero_lt_one) ha'' hc''

def clipped (b : ℕ) := b+markFactor b+1

theorem marked {a : Stocking d} (hm : Marks S x A (markFactor b))
    (ha : ∀ i, clip (clipped b) x i ≤ a i) :
    Marks S (atStock x a) A (markFactor b) := by
  intro i hi hu
  have hs : markFactor b ≤ clipped b := by unfold clipped;omega
  have he : clipped b ≤ 2*clipped b*clipped b := by
    apply Nat.le_mul_of_pos_left
    unfold clipped
    omega
  exact (le_min (hm i hi hu) (hs.trans he)).trans (ha i)

theorem cut {a : Stocking d} (ha : ∀ i, clip (clipped b) x i ≤ a i) :
    ∀ i, clip b x i ≤ a i := by
  intro i
  have h : b ≤ clipped b := by unfold clipped;omega
  exact (min_le_min_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h)).trans (ha i)

end VASS.Ordinary.Raw.Reversible
