import Proofs.Upper.FirstHit.Ordinary

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}

namespace First

theorem next (hp : (Limits.levels d l z d).Bounded W) (hW : 2 ≤ W)
    (ih : Able d l z W n) : Able d l z (degree W) (n+1) := by
  intro G p q N X H S I x b w hN hl hv hn hs hpeak hx hb h
  obtain ⟨h₁,h₂⟩ := threshold_le (X := X) hW hN
  have hZ := h₁.trans hpeak
  by_cases ha : ∃ i ∈ S, Reaches x w i (threshold W N X)
  · obtain ⟨u,v,U,rfl,hne,hu,he,ht,hy⟩ := earliest ha
    obtain ⟨r,hw,hw'⟩ := h.walk.cut
    have he' (i) (hi : i ∈ S) := (he i hi).mono hZ
    have hno (i) (hi : i ∈ S \ U) : ¬Reaches x u i H :=
      (he' i (Finset.mem_sdiff.mp hi).1).no_hit
        ((hy i hi).trans_le (Int.ofNat_le.mpr hZ))
    have hcard : (S \ U).card ≤ n := by
      have := Finset.card_pos.mpr hne
      have := Finset.card_sdiff_add_card_eq_card hu
      omega
    obtain ⟨f,hf⟩ := shorten hp hN hl hv hn hx hu hw (h.part he') ht
    obtain ⟨g,hg⟩ := ih _ _ _ _ _ _ _ _ _ _ _ hN hl hv hn hcard (h₂.trans hpeak)
      (fun i hi => (hy i hi).le) (fun i hi => hb _ (Finset.mem_sdiff.mp hi).1)
      (h.rest hw' Finset.sdiff_subset hno)
    have hj := hg.join hu hne h.inside hw he' hno hb hf
    exact ⟨_,hj.mono le_rfl (factor hW) (fee hW hN)⟩
  · apply last (hp.mono (enlarge W)) hN hl hv hn hx hb h
    exact fun i hi hm => ha ⟨i,hi,hm.mono hZ⟩

theorem induction_bound (hp : (Limits.levels d l z d).Bounded W) (hW : 2 ≤ W)
    (n : ℕ) : Able d l z (Limits.grow W n) n := by
  induction n with
  | zero => simpa only [Limits.grow,pow_zero,pow_one] using initial hp
  | succ n ih =>
    have hm : W ≤ Limits.grow W n := Nat.le_self_pow (by positivity) _
    rw [Limits.grow,pow_succ,pow_mul]
    exact next (hp.mono hm) (hW.trans hm) ih

end First

open Bounds

theorem first_hit : FirstHit := by
  obtain ⟨c,hc⟩ := access_growth
  have he : Within (elementaryFamily Growth.size)
      (fun p => elementary c (Growth.size p)) := ⟨c,fun _ => le_rfl⟩
  obtain ⟨k,hk⟩ := ((he.add (.const 2)).pow (.pow (.const (2^40)) Growth.data.1))
  refine ⟨k,?_⟩
  intro d G p q l z N X T H S I x b w W hN hl hv hn ht hg hx hb h
  let M := elementary c (d+l+z) + 2
  have hd : S.card ≤ d := (Finset.card_le_univ _).trans (Fintype.card_fin d).le
  have hm : Limits.grow M d ≤ W := hk (d,l,z)
  have hp := (hc d l z).mono (Nat.le_add_right _ 2)
  obtain ⟨g,hg'⟩ := First.induction_bound hp (by omega) d G p q N X H S I x b w
    hN hl hv hn hd ((peak_mono hN hm).trans hg) hx hb h
  exact ⟨g,hg'.mono ht hm (Nat.pow_le_pow_right (by omega) hm)⟩

end VASS.Ordinary.Travel
