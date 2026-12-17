import Proofs.Upper.Gap.Theorem
import Proofs.Upper.Scheme.Encode
import Statements.Scheme

namespace VASS.Ordinary.Raw

open Chain Chain.Gap Linear Bounds

variable {d B P R k b m N : ℕ} {J : Journey d} {A : Model d}

theorem fixed_ports (h : ∀ T, A.Valid (visit J) B T) (hp : B ≤ P)
    (hn : B*2^R*2^R ≤ N) : A.Ports J P R N := by
  classical
  let T := (∑ i, A.old i)+1
  have he (i) : A.old i < T :=
    Nat.lt_succ_of_le (Finset.single_le_sum (f := A.old) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have ha := h T
  have hx := of_valid (R := R) (c := 0) ha hp
  refine ⟨by simpa [size] using hx.cols,by simpa [size] using hx.rows,hx.coeff,hx.rhs,
    ha.start,ha.finish,?_⟩
  intro v hs hv
  have hb : portLimit R ≤ 2^R*2^R := by
    rw [← pow_add]
    exact exp_mono (by omega)
  have hg := ha.restore v (2^R) (Nat.pow_pos (by decide)) hs (hv.mono hb)
    (fun i hi => False.elim ((he i).not_ge hi))
  rw [size,mul_one] at hg
  exact Exec.weaken (s := visit J) hg hn

def schemeCost (b : ℕ) := (b + Line.dataSize b)*b

theorem Scheme.ports (h : Scheme J.graph J.start J.finish m)
    (hm : m ≤ b) (hv : BoundUpdates J.graph b) (hd : d ≤ b)
    (hp : schemeCost b ≤ P) (hn : schemeCost b*2^R*2^R ≤ N) :
    ∃ A : Model d, A.Ports J P R N := by
  obtain ⟨s,A,hr,hs,ha⟩ := h.fixed hm hv (hd.trans (Nat.le_add_right b (Line.dataSize b)))
    (Nat.le_add_left ..)
  refine ⟨_,fixed_ports (A := A) (fun T => collapse (ha T) hr ?_) hp hn⟩
  exact Nat.mul_le_mul_left _ (hs.trans hm)

theorem SchemeBase.gap (h : SchemeBase k) : GapPorts k := by
  obtain ⟨a,ha⟩ := h
  have hl := elementary_start (id : ℕ → ℕ)
  have he := hl.elementary a
  have h₂ := (Within.const 2).mul he
  have hf : Within (elementaryFamily id) (fun L => Line.dataSize (elementary a L)) :=
    ((Within.const 1).add h₂).add (h₂.mul he)
  have hp := (Within.const 2).pow hl
  obtain ⟨c,hc⟩ := ((he.add hf).mul he).pair ((hl.mul hp).mul hp)
  refine ⟨c,?_⟩
  rintro d J L hL hd ⟨hl,hv,_,hw,_⟩ hk D
  obtain ⟨m,hm,hs⟩ := ha _ _ _ _ L hd hl hv hk hw
  refine ⟨∅,by simp,?_⟩
  intro B R _ hb hr _
  have ht : L ≤ elementary a L := (Nat.le_add_right ..).trans (elementary_ge a L)
  have hD : 0 < D := hL.trans_le ((Nat.le_add_right ..).trans (elementary_ge c L))
  have hP : schemeCost (elementary a L) ≤ B^D := (hc L).1.trans (power hD hb)
  exact Scheme.ports (J := J) hs hm (fun _ h i => (hv _ h i).trans ht) (hd.trans ht) hP
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hP.trans hr))).trans (hc R).2)

end VASS.Ordinary.Raw
