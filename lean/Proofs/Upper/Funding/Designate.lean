import Proofs.Upper.Funding.Rate

namespace VASS.Ordinary.Raw.Funding

open Rounding Chain Logarithmic Reversible
variable {d k H q b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

theorem enough (hk : 0 < k) :
    Dyadic.reserve (Logarithmic.scale k) (4*factor k H) ≤ depthFactor (level k H) := by
  have hl : k ≤ level k H := Nat.le_add_right ..
  have hb : 0 < 6 * level k H := Nat.mul_pos (by decide) (hk.trans_le hl)
  exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ hb)

theorem designate (s : Schedule J k (level k H)) (hd : d ≤ k)
    {n : Fin s.count → ℕ} (hn : Balance s.cycles s.path J.start J.finish n)
    (hL : 0 < L) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L) (hk : L ≤ k)
    (hw : Run J.graph J.start J.word J.finish) (hz : Linear.marginSize d s.count (L*L) ≤ k)
    (hi : ∀ l, Unfunded J H l → l = i)
    (hb : quota k (level k H) (factor k H) ≤ B)
    (hc : Logarithmic.cost k (level k H) (factor k H) ≤ B)
    (hr : B ≤ R) (hm : B*R ≤ distance J)
    (hf : ∀ p : Raw.Price d, p.Proper J.graph → B*R ≤ p.total J.start J.finish) :
    ∃ A : Model d, A.Realizes J B R := by
  let U := factor k H
  let b := level k H
  let K := Logarithmic.scale k
  let q := (R+1)*Logarithmic.rate K b U
  have hp : 0 < B := (Nat.succ_pos _).trans_le hb
  have hq : 0 < q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨hq',h₁,h₂⟩ := share (hp.trans_le hr) hb
  have h₃ : q ≤ distance J := hq'.trans hm
  rcases Interior.alternative s hd hn hL hl hv hk hw hz hq with
    ⟨r,he,hlo,hhi⟩|⟨p,hp',_,ht⟩
  · have ha : Eligible J.graph J.start.stock J.finish.stock i s.cycles r K b U R := by
      refine ⟨fun z => (Nat.le_mul_of_pos_right q (show 0 < Interior.low k by
        unfold Interior.low; omega)).trans (hlo z),?_⟩
      intro l hl hi'
      have h : distance J ≤ H*max (J.start.stock l) (J.finish.stock l) :=
        le_of_not_gt fun e => hi' (hi _ ⟨hl,e⟩)
      exact pay (hq.trans_le h₃) h₃ hz s.single hhi (h₂.trans hm) h
    obtain ⟨A,hA⟩ := Logarithmic.realize s (hL.trans_le hk) hd
      (enough (hL.trans_le hk)) he ha
    exact ⟨_,hA.enlarge hc⟩
  · exact False.elim ((ht.trans_lt h₁).not_ge (hf _ hp'))

end VASS.Ordinary.Raw.Funding
